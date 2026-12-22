module

public import DictoStacking.Stacking

@[expose] public section

/-!
# The volume of a tetrahedron, in `ℝ × ℝ × ℝ`

* `volume_tetP`: the tetrahedron with corners `0, p, q, r` of `Fin 3 → ℝ` has volume `|det(p, q, r)| / 6` (the image of the
  standard tetrahedron `{m ≥ 0, m₀ + m₁ + m₂ ≤ 1}` of volume `1/6` under the linear map with columns `p, q, r`).
* `volume_hull4`: the same in `P = ℝ × ℝ × ℝ` for the tetrahedron `hull4 u v w s` (the convex combinations of four points):
  `|det(v − u, w − u, s − u)| / 6` (`toP3`, the coordinates, is a measure-preserving equivalence).
* `plane_nullP`, `aedisj_of_sep`, `hull4_le`, `hull4_ge`: a plane has volume zero, so two sets on the two sides of a plane
  overlap in a null set; a tetrahedron lies on the side of a plane where its four corners lie.

The proofs of the first part are copied from DICTO's geometry library (the volume of the standard tetrahedron from the
corner simplex `{u ≥ 0, u₀ + u₁ + u₂ < 2}` of volume `4/3`, cut by three halvings from the ball of the sum norm, whose volume
Mathlib gives).

Credits: Mathlib `MeasureTheory.volume_sum_rpow_lt` (volume of the ℓᵖ ball), `Measure.pi_hyperplane`,
`measurePreserving_pi`, `Measure.addHaar_image_linearMap`, `Measure.addHaar_smul`, `Measure.addHaar_submodule`,
`LinearMap.det_toLin'`, `Matrix.det_fin_three`, `volume_preserving_piFinSuccAbove`, `volume_preserving_finTwoArrow`,
`measure_preimage_add_right`.

With Claude (Anthropic).
-/

namespace DictoStacking.Vol

open MeasureTheory Set Measure Module
open scoped Pointwise

lemma vol_eq_of_sub_null {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t z : Set X}
    (h1 : s ⊆ t) (h2 : t ⊆ s ∪ z) (hz : μ z = 0) : μ s = μ t :=
  le_antisymm (measure_mono h1)
    ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hz, add_zero])))

def l1 (y : Fin 3 → ℝ) : ℝ := |y 0| + |y 1| + |y 2|

lemma continuous_l1 : Continuous l1 := by unfold l1; fun_prop

lemma plane_null (i : Fin 3) (c : ℝ) : volume {y : Fin 3 → ℝ | y i = c} = 0 := by
  rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

lemma l1_rpow (y : Fin 3 → ℝ) : (∑ i, |y i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = l1 y := by
  simp [Real.rpow_one, Fin.sum_univ_three, l1]

lemma gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- The open ball of the sum norm: (4/3) r³. -/
lemma vol_l1_lt {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 3 → ℝ | l1 y < r} = ENNReal.ofReal (4 / 3 * r ^ 3) := by
  have h := MeasureTheory.volume_sum_rpow_lt (Fin 3) (p := 1) le_rfl r
  simp only [l1_rpow, Fintype.card_fin] at h
  rw [h, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [Real.Gamma_two, gamma_four]
  ring

/-- Reflection in the coordinate plane `y i = 0`. -/
def refl (i : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => if j = i then -y j else y j

lemma mp_refl (i : Fin 3) : MeasurePreserving (refl i) := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => volume)
    (f := fun j => if j = i then (Neg.neg : ℝ → ℝ) else id)
    (fun j => by
      split_ifs
      · exact Measure.measurePreserving_neg _
      · exact MeasurePreserving.id _)
  have he : refl i = fun a j => (if j = i then (Neg.neg : ℝ → ℝ) else id) (a j) := by
    funext y j; unfold refl; split_ifs <;> rfl
  rw [he, volume_pi]; exact h

/-- **Half by symmetry.** A measurable set symmetric in the coordinate `i` has half its volume where
`y i > 0`. -/
lemma vol_half (i : Fin 3) {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S)
    (hinv : ∀ y, refl i y ∈ S ↔ y ∈ S) :
    2 * volume (S ∩ {y | 0 < y i}) = volume S := by
  have hm : MeasurableSet {y : Fin 3 → ℝ | 0 < y i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have h1 := measure_inter_add_sdiff (μ := volume) S hm
  have hneg : refl i ⁻¹' (S ∩ {y | 0 < y i}) = S ∩ {y | y i < 0} := by
    ext y; simp [refl, hinv]
  have h2 : volume (S ∩ {y | y i < 0}) = volume (S ∩ {y | 0 < y i}) := by
    rw [← hneg]; exact (mp_refl i).measure_preimage (hS.inter hm).nullMeasurableSet
  have h3 : volume (S ∩ {y | y i < 0}) = volume (S \ {y | 0 < y i}) := by
    apply vol_eq_of_sub_null (z := {y | y i = 0})
    · intro y hy
      simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq] at hy ⊢
      exact ⟨hy.1, fun h => lt_asymm hy.2 h⟩
    · intro y hy
      simp only [mem_sdiff, mem_ofPred_eq, not_lt] at hy
      rcases lt_or_eq_of_le hy.2 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr h
    · exact plane_null i 0
  rw [← h1, ← h3, h2, two_mul]

lemma l1_refl (i : Fin 3) (y : Fin 3 → ℝ) : l1 (refl i y) = l1 y := by
  fin_cases i <;> simp [l1, refl]

lemma refl_apply_ne {i j : Fin 3} (h : j ≠ i) (y : Fin 3 → ℝ) : refl i y j = y j := by
  simp [refl, h]

lemma refl_apply_self (i : Fin 3) (y : Fin 3 → ℝ) : refl i y i = -y i := by
  simp [refl]

lemma ennreal_half {x : ENNReal} {c : ℝ} (_hc : 0 ≤ c) (h : 2 * x = ENNReal.ofReal (2 * c)) :
    x = ENNReal.ofReal c := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h

/-- Half a closed ball: {y i > 0, l1 y ≤ r} has volume (2/3) r³. -/

lemma vol_corner :
    volume {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 < 2} =
      ENNReal.ofReal (4 / 3) := by
  set S0 := {y : Fin 3 → ℝ | l1 y < 2}
  set S1 := S0 ∩ {y | 0 < y 0}
  set S2 := S1 ∩ {y | 0 < y 1}
  set S3 := S2 ∩ {y | 0 < y 2}
  have m0 : MeasurableSet S0 := measurableSet_lt continuous_l1.measurable measurable_const
  have mi : ∀ i : Fin 3, MeasurableSet {y : Fin 3 → ℝ | 0 < y i} := fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have m1 : MeasurableSet S1 := m0.inter (mi 0)
  have m2 : MeasurableSet S2 := m1.inter (mi 1)
  have e1 := vol_half 0 m0 (fun y => by simp [S0, l1_refl])
  have e2 := vol_half 1 m1 (fun y => by
    simp only [S1, S0, mem_inter_iff, mem_ofPred_eq, l1_refl, refl_apply_ne (by decide : (0 : Fin 3) ≠ 1)])
  have e3 := vol_half 2 m2 (fun y => by
    simp only [S2, S1, S0, mem_inter_iff, mem_ofPred_eq, l1_refl,
      refl_apply_ne (by decide : (0 : Fin 3) ≠ 2), refl_apply_ne (by decide : (1 : Fin 3) ≠ 2)])
  have hS0 : volume S0 = ENNReal.ofReal (32 / 3) := by
    rw [vol_l1_lt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h3 : volume S3 = ENNReal.ofReal (4 / 3) := by
    rw [hS0] at e1
    have v1 := ennreal_half (by norm_num) (show 2 * volume S1 = ENNReal.ofReal (2 * (16 / 3)) by
      rw [e1]; norm_num)
    rw [v1] at e2
    have v2 := ennreal_half (by norm_num) (show 2 * volume S2 = ENNReal.ofReal (2 * (8 / 3)) by
      rw [e2]; norm_num)
    rw [v2] at e3
    exact ennreal_half (by norm_num) (show 2 * volume S3 = ENNReal.ofReal (2 * (4 / 3)) by
      rw [e3]; norm_num)
  rw [← h3]
  symm
  apply vol_eq_of_sub_null (z := {y | y 0 = 0} ∪ {y | y 1 = 0} ∪ {y | y 2 = 0})
  · rintro y ⟨⟨⟨h0, ha⟩, hb⟩, hc⟩
    simp only [S0, l1, mem_ofPred_eq] at h0 ha hb hc
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc] at h0
    exact ⟨ha.le, hb.le, hc.le, h0⟩
  · rintro y ⟨ha, hb, hc, hs⟩
    by_cases h0 : y 0 = 0
    · exact Or.inr (Or.inl (Or.inl h0))
    by_cases h1 : y 1 = 0
    · exact Or.inr (Or.inl (Or.inr h1))
    by_cases h2 : y 2 = 0
    · exact Or.inr (Or.inr h2)
    have ha' := lt_of_le_of_ne ha (Ne.symm h0)
    have hb' := lt_of_le_of_ne hb (Ne.symm h1)
    have hc' := lt_of_le_of_ne hc (Ne.symm h2)
    refine Or.inl ⟨⟨⟨?_, ha'⟩, hb'⟩, hc'⟩
    simp only [S0, l1, mem_ofPred_eq]
    rw [abs_of_pos ha', abs_of_pos hb', abs_of_pos hc']; exact hs
  · exact measure_union_null (measure_union_null (plane_null 0 0) (plane_null 1 0)) (plane_null 2 0)
/-- The standard tetrahedron of `Fin 3 → ℝ`. -/
def stdT : Set (Fin 3 → ℝ) := {m | 0 ≤ m 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 ∧ m 0 + m 1 + m 2 ≤ 1}

/-- The coordinate sum, as a linear form. -/
def sumF : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u 0 + u 1 + u 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma sumF_ker_ne_top : LinearMap.ker sumF ≠ ⊤ := by
  intro h
  have : (Pi.single 0 1 : Fin 3 → ℝ) ∈ LinearMap.ker sumF := h ▸ Submodule.mem_top
  simp [sumF] at this

lemma sumPlane_null (c : ℝ) : volume {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = c} = 0 := by
  have e : {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = c} =
      (fun h => (-(c • Pi.single 0 1 : Fin 3 → ℝ)) + h) ⁻¹' (LinearMap.ker sumF : Set (Fin 3 → ℝ)) := by
    ext u; simp [sumF]; constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ sumF_ker_ne_top

lemma volume_stdT : volume stdT = ENNReal.ofReal (1 / 6) := by
  set C := {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 < 2}
  have hC : volume ((1 / 2 : ℝ) • C) = ENNReal.ofReal (1 / 6) := by
    rw [Measure.addHaar_smul, vol_corner, Module.finrank_fin_fun, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have hmem : ∀ m, m ∈ (1 / 2 : ℝ) • C ↔ 0 ≤ m 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 ∧ m 0 + m 1 + m 2 < 1 := by
    intro m
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    simp only [C, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at a b c d ⊢ <;> linarith
    · rintro ⟨a, b, c, d⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  rw [← hC]
  symm
  refine vol_eq_of_sub_null (z := {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = 1}) (fun m hm => ?_) (fun m hm => ?_)
    (sumPlane_null 1)
  · obtain ⟨a, b, c, d⟩ := (hmem m).1 hm; exact ⟨a, b, c, d.le⟩
  · obtain ⟨a, b, c, d⟩ := hm
    rcases d.lt_or_eq with h | h
    · exact Or.inl ((hmem m).2 ⟨a, b, c, h⟩)
    · exact Or.inr h

lemma stdT_compact : IsCompact stdT := by
  have hc : IsClosed stdT := by
    simp only [stdT, Set.ofPred_and]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter ((isClosed_le continuous_const
      (continuous_apply 1)).inter ((isClosed_le continuous_const (continuous_apply 2)).inter
      (isClosed_le (by fun_prop) continuous_const)))
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  rintro m ⟨h0, h1, h2, hs⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

/-- The determinant of the columns `p, q, r`. -/
def trip (p q r : Fin 3 → ℝ) : ℝ :=
  p 0 * (q 1 * r 2 - q 2 * r 1) - p 1 * (q 0 * r 2 - q 2 * r 0) + p 2 * (q 0 * r 1 - q 1 * r 0)

/-- The matrix with columns `p, q, r`. -/
def linM (p q r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![p, q, r] j i

lemma det_linM (p q r : Fin 3 → ℝ) : (linM p q r).det = trip p q r := by
  simp [Matrix.det_fin_three, linM, trip]; ring

/-- The tetrahedron with corners `0, p, q, r`. -/
def tetP (p q r : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ x = a • p + b • q + c • r}

lemma tetP_eq (p q r : Fin 3 → ℝ) : tetP p q r = Matrix.toLin' (linM p q r) '' stdT := by
  ext x; constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨![a, b, c], ⟨by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hs⟩, ?_⟩
    funext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, linM]; ring
  · rintro ⟨m, ⟨h0, h1, h2, hs⟩, rfl⟩
    refine ⟨m 0, m 1, m 2, h0, h1, h2, hs, ?_⟩
    funext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, linM]; ring

/-- **The tetrahedron `0, p, q, r` has volume `|det(p, q, r)| / 6`.** -/
theorem volume_tetP (p q r : Fin 3 → ℝ) : volume (tetP p q r) = ENNReal.ofReal (|trip p q r| / 6) := by
  rw [tetP_eq, Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_linM, volume_stdT,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

lemma tetP_compact (p q r : Fin 3 → ℝ) : IsCompact (tetP p q r) := by
  rw [tetP_eq]; exact stdT_compact.image (LinearMap.continuous_of_finiteDimensional _)

/-! ### From `Fin 3 → ℝ` to `P` -/

/-- The coordinates: `v ↦ (v 0, v 1, v 2)`, a measurable equivalence. -/
def toP3 : (Fin 3 → ℝ) ≃ᵐ P :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

lemma toP3_apply (v : Fin 3 → ℝ) : toP3 v = (v 0, v 1, v 2) := rfl

lemma mp_toP3 : MeasurePreserving toP3 volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

/-- A point of `P` as a vector of `Fin 3 → ℝ`. -/
def gv (p : P) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

/-- The tetrahedron with corners `u, v, w, s`: their convex combinations. -/
def hull4 (u v w s : P) : Set P :=
  {p | ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧ p = a • u + b • v + c • w + d • s}

lemma preimage_hull4 (u v w s : P) :
    toP3 ⁻¹' hull4 u v w s = (fun x => x + -gv u) ⁻¹' tetP (gv (v - u)) (gv (w - u)) (gv (s - u)) := by
  ext x
  simp only [mem_preimage, hull4, tetP, Set.mem_ofPred_eq, toP3_apply]
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hs, h⟩
    have h0 := congrArg (fun q : P => q.1) h
    have h1 := congrArg (fun q : P => q.2.1) h
    have h2 := congrArg (fun q : P => q.2.2) h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 h1 h2
    refine ⟨b, c, d, hb, hc, hd, by linarith, ?_⟩
    funext i
    fin_cases i
    · simp [gv]; linear_combination h0 + u.1 * hs
    · simp [gv]; linear_combination h1 + u.2.1 * hs
    · simp [gv]; linear_combination h2 + u.2.2 * hs
  · rintro ⟨b, c, d, hb, hc, hd, hs, h⟩
    refine ⟨1 - b - c - d, b, c, d, by linarith, hb, hc, hd, by ring, ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [gv] at h0 h1 h2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp; linear_combination h0
    · simp; linear_combination h1
    · simp; linear_combination h2

/-- **The tetrahedron `u, v, w, s` of `P` has volume `|det(v − u, w − u, s − u)| / 6`.** -/
theorem volume_hull4 (u v w s : P) :
    volume (hull4 u v w s) = ENNReal.ofReal (|trip (gv (v - u)) (gv (w - u)) (gv (s - u))| / 6) := by
  rw [← mp_toP3.measure_preimage_equiv, preimage_hull4, measure_preimage_add_right, volume_tetP]

lemma measurableSet_hull4 (u v w s : P) : MeasurableSet (hull4 u v w s) := by
  have h : MeasurableSet (toP3 ⁻¹' hull4 u v w s) := by
    rw [preimage_hull4]
    exact (tetP_compact _ _ _).isClosed.measurableSet.preimage (measurable_add_const _)
  exact toP3.measurableSet_preimage.mp h

lemma toP3_smul (r : ℝ) (v : Fin 3 → ℝ) : toP3 (r • v) = r • toP3 v := by simp [toP3_apply]

/-- **Scaling by `r` multiplies volumes in `P` by `|r|³`.** -/
lemma volume_smulP (r : ℝ) (S : Set P) : volume (r • S) = ENNReal.ofReal (|r| ^ 3) * volume S := by
  rw [← mp_toP3.measure_preimage_equiv, ← mp_toP3.measure_preimage_equiv S]
  have h : toP3 ⁻¹' (r • S) = r • (toP3 ⁻¹' S) := by
    ext x
    simp only [mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨toP3.symm y, by rw [toP3.apply_symm_apply]; exact hy, ?_⟩
      apply toP3.injective
      rw [toP3_smul, toP3.apply_symm_apply, hxy]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨toP3 v, hv, by rw [toP3_smul]⟩
  rw [h, Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow]

/-! ### Planes -/

/-- The dot product on `P`. -/
def dotP (n p : P) : ℝ := n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2

lemma dotP_comb (n u v w s : P) (a b c d : ℝ) :
    dotP n (a • u + b • v + c • w + d • s) = a * dotP n u + b * dotP n v + c * dotP n w + d * dotP n s := by
  simp only [dotP, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma hull4_le {n u v w s : P} {e : ℝ} (hu : dotP n u ≤ e) (hv : dotP n v ≤ e) (hw : dotP n w ≤ e) (hs : dotP n s ≤ e)
    {p : P} (hp : p ∈ hull4 u v w s) : dotP n p ≤ e := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, rfl⟩ := hp
  have he : a * e + b * e + c * e + d * e = e := by
    rw [← add_mul, ← add_mul, ← add_mul, hsum, one_mul]
  rw [dotP_comb]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb, mul_le_mul_of_nonneg_left hw hc,
    mul_le_mul_of_nonneg_left hs hd]

lemma hull4_ge {n u v w s : P} {e : ℝ} (hu : e ≤ dotP n u) (hv : e ≤ dotP n v) (hw : e ≤ dotP n w) (hs : e ≤ dotP n s)
    {p : P} (hp : p ∈ hull4 u v w s) : e ≤ dotP n p := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, rfl⟩ := hp
  have he : a * e + b * e + c * e + d * e = e := by
    rw [← add_mul, ← add_mul, ← add_mul, hsum, one_mul]
  rw [dotP_comb]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb, mul_le_mul_of_nonneg_left hw hc,
    mul_le_mul_of_nonneg_left hs hd]

/-- **A plane of `P` has volume zero** (moved to `Fin 3 → ℝ`, a translate of the kernel of a nonzero linear form). -/
lemma plane_nullP (n : P) (e : ℝ) (hn : dotP n n ≠ 0) : volume {p : P | dotP n p = e} = 0 := by
  rw [← mp_toP3.measure_preimage_equiv]
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => dotP n (toP3 x)
      map_add' := fun x y => by simp only [toP3_apply, dotP, Pi.add_apply]; ring
      map_smul' := fun r x => by
        simp only [toP3_apply, dotP, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hgv : toP3 (gv n) = n := by simp [toP3_apply, gv]
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : gv n ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    change dotP n (toP3 (gv n)) = 0 at this
    rw [hgv] at this
    exact hn this
  set t := e / dotP n n
  have ht : t * dotP n n = e := div_mul_cancel₀ e hn
  have e' : toP3 ⁻¹' {p : P | dotP n p = e} = (fun h => -(t • gv n) + h) ⁻¹' (LinearMap.ker f : Set (Fin 3 → ℝ)) := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker]
    change dotP n (toP3 x) = e ↔ dotP n (toP3 (-(t • gv n) + x)) = 0
    have : dotP n (toP3 (-(t • gv n) + x)) = dotP n (toP3 x) - t * dotP n n := by
      simp only [toP3_apply, dotP, gv, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [this, ht, sub_eq_zero]
  rw [e', measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hker

/-- Two sets on the two sides of a plane overlap in a null set. -/
lemma aedisj_of_sep {S T : Set P} {n : P} {e : ℝ} (hn : dotP n n ≠ 0) (hS : ∀ p ∈ S, dotP n p ≤ e)
    (hT : ∀ p ∈ T, e ≤ dotP n p) : AEDisjoint volume S T :=
  measure_mono_null (fun p hp => (le_antisymm (hS p hp.1) (hT p hp.2) : dotP n p = e)) (plane_nullP n e hn)

end DictoStacking.Vol
