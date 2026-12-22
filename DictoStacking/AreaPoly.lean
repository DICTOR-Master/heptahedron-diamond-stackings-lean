module

public import DictoStacking.FaceShare
public import DictoStacking.VolTet

@[expose] public section

/-!
# Areas of convex polygons in `ℝ × ℝ`

* `volume_stdT2`: the triangle `{q ≥ 0, q₁ + q₂ ≤ 1}` has area `1/2` (with its mirror image `q ↦ (1, 1) - q` it fills the unit
  square, the two meeting in a line, of area zero).
* `volume_tri3`: the triangle `u, v, w` has area `|det(v − u, w − u)| / 2` (the image of the standard triangle under a linear
  map, then a translation).
* `volume_poly_fan`: a polygon `Poly H` that is covered by triangles with corners in it, any two separated by a line, has as
  area the sum of their areas; the corners and lines are rational, and the conditions are one decidable statement.

Credits: Mathlib `Measure.addHaar_image_linearMap`, `LinearMap.det_toMatrix`, `Measure.addHaar_submodule`,
`Measure.measurePreserving_sub_left`, `Real.volume_Icc`, `Measure.prod_prod`, `measure_iUnion₀`.

With Claude (Anthropic).
-/

namespace DictoStacking.Area

open MeasureTheory Set Vol

/-- The dot product on `ℝ × ℝ`. -/
def dot2 (n q : ℝ × ℝ) : ℝ := n.1 * q.1 + n.2 * q.2

/-- **A line of `ℝ × ℝ` has area zero.** -/
lemma line_null2 (n : ℝ × ℝ) (e : ℝ) (hn : dot2 n n ≠ 0) : volume {q : ℝ × ℝ | dot2 n q = e} = 0 := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := dot2 n
      map_add' := fun p q => by simp only [dot2, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p => by simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : n ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    exact hn this
  set t := e / dot2 n n
  have ht : t * dot2 n n = e := div_mul_cancel₀ e hn
  have e' : {q : ℝ × ℝ | dot2 n q = e} = (fun h => -(t • n) + h) ⁻¹' (LinearMap.ker f : Set (ℝ × ℝ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    change dot2 n p = e ↔ dot2 n (-(t • n) + p) = 0
    have : dot2 n (-(t • n) + p) = dot2 n p - t * dot2 n n := by
      simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this, ht, sub_eq_zero]
  rw [e', measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hker

/-- The standard triangle. -/
def stdT2 : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

lemma stdT2_closed : IsClosed stdT2 := by
  simp only [stdT2, Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (by fun_prop) continuous_const))

lemma stdT2_compact : IsCompact stdT2 := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    stdT2_closed ?_
  rintro q ⟨h1, h2, h3⟩
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- **The standard triangle has area `1/2`.** -/
lemma volume_stdT2 : volume stdT2 = ENNReal.ofReal (1 / 2) := by
  set T' : Set (ℝ × ℝ) := {q | q.1 ≤ 1 ∧ q.2 ≤ 1 ∧ 1 ≤ q.1 + q.2}
  have hσ : MeasurePreserving (fun q : ℝ × ℝ => (1 - q.1, 1 - q.2)) volume volume :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (Measure.measurePreserving_sub_left volume (1 : ℝ))
  have hpre : (fun q : ℝ × ℝ => (1 - q.1, 1 - q.2)) ⁻¹' stdT2 = T' := by
    ext q; simp only [mem_preimage, stdT2, T', Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  have hT' : volume T' = volume stdT2 := by
    rw [← hpre]; exact hσ.measure_preimage stdT2_closed.measurableSet.nullMeasurableSet
  have hT'm : MeasurableSet T' := by
    rw [← hpre]; exact stdT2_closed.measurableSet.preimage hσ.measurable
  have hsq : stdT2 ∪ T' = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext q; simp only [mem_union, stdT2, T', Set.mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
      · exact ⟨⟨by linarith, a⟩, ⟨by linarith, b⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rcases le_total (q.1 + q.2) 1 with h | h
      · exact Or.inl ⟨a, c, h⟩
      · exact Or.inr ⟨b, d, h⟩
  have hdisj : AEDisjoint volume stdT2 T' := by
    refine measure_mono_null (t := {q : ℝ × ℝ | dot2 (1, 1) q = 1}) ?_ (line_null2 _ _ (by norm_num [dot2]))
    rintro q ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
    simp only [dot2, Set.mem_ofPred_eq, one_mul]; linarith
  have h1 : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp
  rw [← hsq, measure_union₀ hT'm.nullMeasurableSet hdisj, hT'] at h1
  apply ennreal_half (by norm_num)
  rw [two_mul, h1]; norm_num

/-- The linear map `q ↦ q₁ v + q₂ w`. -/
def linT (v w : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w

lemma linT_apply (v w q : ℝ × ℝ) : linT v w q = q.1 • v + q.2 • w := rfl

/-- The determinant of `v, w`. -/
def cr2 (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

lemma det_linT (v w : ℝ × ℝ) : LinearMap.det (linT v w) = cr2 v w := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, linT_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, cr2]
  ring

/-- The triangle with corners `u, v, w`: their convex combinations. -/
def tri3 (u v w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ q = a • u + b • v + c • w}

lemma tri3_eq (u v w : ℝ × ℝ) : tri3 u v w = (fun q => q + -u) ⁻¹' (linT (v - u) (w - u) '' stdT2) := by
  ext q
  simp only [tri3, mem_preimage, mem_image, stdT2, Set.mem_ofPred_eq, linT_apply]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨(b, c), ⟨hb, hc, by linarith⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.fst_neg, smul_eq_mul]
      linear_combination (-u.1) * hs
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_neg, smul_eq_mul]
      linear_combination (-u.2) * hs
  · rintro ⟨⟨b, c⟩, ⟨hb, hc, hs⟩, h⟩
    refine ⟨1 - b - c, b, c, by simp only at hs; linarith, hb, hc, by ring, ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.fst_neg, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
      Prod.snd_neg, smul_eq_mul] at h1 h2
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -h1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -h2

/-- **The triangle `u, v, w` has area `|det(v − u, w − u)| / 2`.** -/
theorem volume_tri3 (u v w : ℝ × ℝ) : volume (tri3 u v w) = ENNReal.ofReal (|cr2 (v - u) (w - u)| / 2) := by
  rw [tri3_eq, measure_preimage_add_right, Measure.addHaar_image_linearMap, det_linT, volume_stdT2,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

lemma measurableSet_tri3 (u v w : ℝ × ℝ) : MeasurableSet (tri3 u v w) := by
  rw [tri3_eq]
  exact (stdT2_compact.image (LinearMap.continuous_of_finiteDimensional _)).isClosed.measurableSet.preimage
    (measurable_add_const _)

lemma dot2_comb (n u v w : ℝ × ℝ) (a b c : ℝ) :
    dot2 n (a • u + b • v + c • w) = a * dot2 n u + b * dot2 n v + c * dot2 n w := by
  simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma tri3_le {n u v w : ℝ × ℝ} {e : ℝ} (hu : dot2 n u ≤ e) (hv : dot2 n v ≤ e) (hw : dot2 n w ≤ e)
    {q : ℝ × ℝ} (hq : q ∈ tri3 u v w) : dot2 n q ≤ e := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hq
  have he : a * e + b * e + c * e = e := by rw [← add_mul, ← add_mul, hs, one_mul]
  rw [dot2_comb]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb, mul_le_mul_of_nonneg_left hw hc]

lemma tri3_ge {n u v w : ℝ × ℝ} {e : ℝ} (hu : e ≤ dot2 n u) (hv : e ≤ dot2 n v) (hw : e ≤ dot2 n w)
    {q : ℝ × ℝ} (hq : q ∈ tri3 u v w) : e ≤ dot2 n q := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hq
  have he : a * e + b * e + c * e = e := by rw [← add_mul, ← add_mul, hs, one_mul]
  rw [dot2_comb]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb, mul_le_mul_of_nonneg_left hw hc]

/-! ### Rational corners -/

def toR2 (v : Q2) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

def dotQ (n v : Q2) : ℚ := n.1 * v.1 + n.2 * v.2

def crQ (t : Q2 × Q2 × Q2) : ℚ := (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1)

/-- The triangle with rational corners `t`. -/
def triQ (t : Q2 × Q2 × Q2) : Set (ℝ × ℝ) := tri3 (toR2 t.1) (toR2 t.2.1) (toR2 t.2.2)

theorem triQ_of (t : Q2 × Q2 × Q2) {q : ℝ × ℝ} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hq : q = a • toR2 t.1 + b • toR2 t.2.1 + c • toR2 t.2.2) : q ∈ triQ t :=
  ⟨a, b, c, ha, hb, hc, hs, hq⟩

theorem volume_triQ (t : Q2 × Q2 × Q2) : volume (triQ t) = ENNReal.ofReal (|(crQ t : ℝ)| / 2) := by
  rw [triQ, volume_tri3]
  congr 3
  simp only [cr2, crQ, toR2, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma dot2_toR2 (n v : Q2) : dot2 (toR2 n) (toR2 v) = ((dotQ n v : ℚ) : ℝ) := by
  simp only [dot2, toR2, dotQ]; push_cast; ring

/-- A separating line for two rational triangles: nonzero normal, the first on the side `≤ e`, the second on `≥ e`. -/
def sepOK (s : Q2 × ℚ) (t t' : Q2 × Q2 × Q2) : Prop :=
  s.1 ≠ (0, 0) ∧ dotQ s.1 t.1 ≤ s.2 ∧ dotQ s.1 t.2.1 ≤ s.2 ∧ dotQ s.1 t.2.2 ≤ s.2 ∧
    s.2 ≤ dotQ s.1 t'.1 ∧ s.2 ≤ dotQ s.1 t'.2.1 ∧ s.2 ≤ dotQ s.1 t'.2.2

instance (s : Q2 × ℚ) (t t' : Q2 × Q2 × Q2) : Decidable (sepOK s t t') := by unfold sepOK; infer_instance

lemma aedisj_of_sepOK {s : Q2 × ℚ} {t t' : Q2 × Q2 × Q2} (h : sepOK s t t') :
    AEDisjoint volume (triQ t) (triQ t') := by
  obtain ⟨hn, h1, h2, h3, h4, h5, h6⟩ := h
  have hn' : dot2 (toR2 s.1) (toR2 s.1) ≠ 0 := by
    intro h0
    simp only [dot2, toR2] at h0
    have ha : (s.1.1 : ℝ) = 0 := by nlinarith [sq_nonneg (s.1.1 : ℝ), sq_nonneg (s.1.2 : ℝ)]
    have hb : (s.1.2 : ℝ) = 0 := by nlinarith [sq_nonneg (s.1.1 : ℝ), sq_nonneg (s.1.2 : ℝ)]
    exact hn (Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb))
  have c : ∀ {v : Q2} {x : ℚ}, dotQ s.1 v ≤ x → dot2 (toR2 s.1) (toR2 v) ≤ (x : ℝ) := fun hv => by
    rw [dot2_toR2]; exact_mod_cast hv
  have c' : ∀ {v : Q2} {x : ℚ}, x ≤ dotQ s.1 v → (x : ℝ) ≤ dot2 (toR2 s.1) (toR2 v) := fun hv => by
    rw [dot2_toR2]; exact_mod_cast hv
  refine measure_mono_null (t := {q | dot2 (toR2 s.1) q = (s.2 : ℝ)}) ?_ (line_null2 _ _ hn')
  rintro q ⟨hq, hq'⟩
  exact le_antisymm (tri3_le (c h1) (c h2) (c h3) hq) (tri3_ge (c' h4) (c' h5) (c' h6) hq')

lemma mem_poly_of_inH {H : List HP} {v : Q2} (h : inH H v = true) : toR2 v ∈ Poly H := by
  intro g hg
  simp only [inH, List.all_eq_true, decide_eq_true_eq] at h
  have := h g hg
  simp only [toR2]
  exact_mod_cast this

lemma triQ_sub_poly {H : List HP} {t : Q2 × Q2 × Q2} (h1 : inH H t.1 = true) (h2 : inH H t.2.1 = true)
    (h3 : inH H t.2.2 = true) : triQ t ⊆ Poly H := by
  intro q hq g hg
  have k : ∀ v : Q2, inH H v = true → dot2 ((g.1 : ℝ), (g.2.1 : ℝ)) (toR2 v) ≤ g.2.2 := fun v hv =>
    mem_poly_of_inH hv g hg
  exact tri3_le (k _ h1) (k _ h2) (k _ h3) hq

/-- **The area of a polygon from a certified triangulation.** -/
theorem volume_poly_fan {n : ℕ} (H : List HP) (T : Fin n → Q2 × Q2 × Q2) (S : Fin n → Fin n → Q2 × ℚ)
    (hcov : Poly H ⊆ ⋃ i, triQ (T i))
    (hchk : (∀ i, inH H (T i).1 = true ∧ inH H (T i).2.1 = true ∧ inH H (T i).2.2 = true) ∧
      ∀ i j, i ≠ j → sepOK (S i j) (T i) (T j)) :
    volume (Poly H) = ∑ i, ENNReal.ofReal (|(crQ (T i) : ℝ)| / 2) := by
  have heq : Poly H = ⋃ i, triQ (T i) :=
    Subset.antisymm hcov (iUnion_subset fun i => triQ_sub_poly (hchk.1 i).1 (hchk.1 i).2.1 (hchk.1 i).2.2)
  rw [heq, measure_iUnion₀ (fun i j hij => aedisj_of_sepOK (hchk.2 i j hij))
    (fun i => (measurableSet_tri3 _ _ _).nullMeasurableSet), tsum_fintype]
  simp only [volume_triQ]

end DictoStacking.Area
