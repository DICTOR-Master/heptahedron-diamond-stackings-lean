module

public import DictoStacking.FaceArea
public import DictoStacking.FaceWord

@[expose] public section

/-!
# Proposition 3 of paper #127: the area shares 1/7 and 6/7, for every word

`planeArea m S` is the area of `S` in the plane `x - y - z = 4m`, measured in the coordinates `(y, z)` of the plane (the
point `(4m + y + z, y, z)`); the true area is `√3` times it, so shares are the same. The map from a reference window to the
plane (`frameR m` after a lattice shift, `faces_top`, `faces_bot`) is affine (`gw_aff`, `frameR_aff`), so in the coordinates
`(y, z)` it multiplies every area by one constant `k`, `0 < k < ∞` (`area_frame`). Hence the shares and the ratio
pentagon : triangle are those of the reference faces (`FaceArea`): every pentagon face meets the faces across the plane in the
shares `1/7` and `6/7` (`prop3_shares_lo`, `prop3_shares_up`), and has the area of seven triangle faces (`prop3_seven`).

With Claude (Anthropic).
-/

namespace DictoStacking

open MeasureTheory Set Area
open DictoBonds (Z3 sv)

/-- The area in the plane `x - y - z = 4m`, in the coordinates `(y, z)`. -/
noncomputable def planeArea (m : ℤ) (S : Set P) : ENNReal :=
  volume ((fun q : ℝ × ℝ => (4 * (m : ℝ) + q.1 + q.2, q.1, q.2)) ⁻¹' S)

/-- The turn's rotation as a linear map. -/
noncomputable def rotL : P →ₗ[ℝ] P where
  toFun := rot
  map_add' p q := Prod.ext (by simp only [rot, Prod.fst_add, Prod.snd_add]; ring)
    (Prod.ext (by simp only [rot, Prod.fst_add, Prod.snd_add]; ring) (by simp only [rot, Prod.fst_add, Prod.snd_add]; ring))
  map_smul' r p := Prod.ext (by simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
    (Prod.ext (by simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
      (by simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring))

theorem turn_aff (M p : P) : turn M p = rotL p + (M - rotL M) := by
  change M + rotL (p - M) = rotL p + (M - rotL M)
  rw [map_sub]; abel

/-- **The layer maps are affine.** -/
theorem gw_aff (w : ℕ → Bool) (M : ℕ → P) (n : ℕ) : ∃ A : P →ₗ[ℝ] P, ∃ b : P, ∀ p, gw w M n p = A p + b := by
  induction n with
  | zero => exact ⟨LinearMap.id, 0, fun p => by simp [gw]⟩
  | succ n ih =>
    obtain ⟨A, b, h⟩ := ih
    by_cases hw : w (n + 1) = true
    · refine ⟨A ∘ₗ rotL, A (M (n + 1) - rotL (M (n + 1))) + b, fun p => ?_⟩
      simp only [gw, hw, if_true, Equiv.trans_apply]
      rw [h]
      change A (turn (M (n + 1)) p) + b = _
      rw [turn_aff, map_add, LinearMap.comp_apply, add_assoc]
    · refine ⟨A, b, fun p => ?_⟩
      simp only [gw, hw, Bool.false_eq_true, if_false]
      exact h p

theorem frameR_aff (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) :
    ∃ A : P →ₗ[ℝ] P, ∃ b : P, ∀ q, frameR w M m q = A q + b := by
  obtain ⟨A, b, h⟩ := gw_aff w M (m - 1).toNat
  refine ⟨(1 / 6 : ℝ) • A, A (0, -2 * (lift w m : ℝ), -2 * (lift w m : ℝ)) + b, fun q => ?_⟩
  unfold frameR gZ
  rw [h]
  have e : ((q.1 / 6, (q.2.1 - 12 * (lift w m : ℝ)) / 6, (q.2.2 - 12 * (lift w m : ℝ)) / 6) : P) =
      (1 / 6 : ℝ) • q + (0, -2 * (lift w m : ℝ), -2 * (lift w m : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  rw [e, map_add, map_smul, LinearMap.smul_apply, add_assoc]

theorem frameR_injective (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) : Function.Injective (frameR w M m) := by
  intro p p' h
  unfold frameR at h
  have h' := (gZ w M m).injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

theorem emb_injective (c : ℤ) : Function.Injective (emb c) := by
  intro q q' h
  simp only [emb, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.2.2

/-- The coordinates of the plane as a linear map. -/
noncomputable def embL : (ℝ × ℝ) →ₗ[ℝ] P := LinearMap.prod (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) LinearMap.id

theorem emb_eq (c : ℤ) (q : ℝ × ℝ) : emb c q = embL q + ((c : ℝ), 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [emb, embL] <;> ring

theorem f2_plane (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) (d : Z3) (hd : sv d = 0) (q : ℝ × ℝ) :
    f2 (frameR w M m (emb (24 * dLo (letter w m)) q + castZ d)) = 4 * (m : ℝ) := by
  rw [f2_frameR, f2_add, f2_castZ, hd, ← lift_lo w m]
  simp only [f2, emb]; push_cast; ring

/-- **The map from the reference window to the plane multiplies areas by one constant.** -/
theorem area_frame (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) :
    ∃ k : ENNReal, k ≠ 0 ∧ k ≠ ⊤ ∧ ∀ d : Z3, sv d = 0 → ∀ X : Set (ℝ × ℝ),
      planeArea m (frameR w M m '' ((fun p => p + castZ d) '' (emb (24 * dLo (letter w m)) '' X))) = k * volume X := by
  obtain ⟨A, b, hA⟩ := frameR_aff w M m
  set c := 24 * dLo (letter w m)
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.snd ℝ ℝ (ℝ × ℝ) ∘ₗ A ∘ₗ embL
  let β : Z3 → ℝ × ℝ := fun d => (A (((c : ℝ), 0, 0) + castZ d) + b).2
  have hpr : ∀ d q, (frameR w M m (emb c q + castZ d)).2 = L q + β d := by
    intro d q
    rw [hA, emb_eq, add_assoc, map_add]
    simp only [Prod.snd_add, L, β, LinearMap.comp_apply, LinearMap.snd_apply]
    abel
  have hpt : ∀ d, sv d = 0 → ∀ q, frameR w M m (emb c q + castZ d) =
      (4 * (m : ℝ) + (L q + β d).1 + (L q + β d).2, (L q + β d).1, (L q + β d).2) := by
    intro d hd q
    have hf := f2_plane w M m d hd q
    have h2 := hpr d q
    set r := frameR w M m (emb c q + castZ d)
    rw [← h2]
    simp only [f2] at hf
    exact Prod.ext (by simp only; linarith) rfl
  have hset : ∀ d, sv d = 0 → ∀ X : Set (ℝ × ℝ),
      (fun q : ℝ × ℝ => (4 * (m : ℝ) + q.1 + q.2, q.1, q.2)) ⁻¹'
        (frameR w M m '' ((fun p => p + castZ d) '' (emb c '' X))) = (fun q => q + -β d) ⁻¹' (L '' X) := by
    intro d hd X
    ext p
    simp only [mem_preimage, Set.image_image, mem_image]
    constructor
    · rintro ⟨x, hx, hxp⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg Prod.snd hxp
      rw [hpr] at this
      simp only [Prod.mk.eta] at this
      rw [← this]; abel
    · rintro ⟨x, hx, hLx⟩
      refine ⟨x, hx, ?_⟩
      rw [hpt d hd x]
      have hp : L x + β d = p := by rw [hLx]; abel
      rw [hp]
  have hdet : LinearMap.det L ≠ 0 := by
    intro h0
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
    rw [LinearMap.ker_eq_bot]
    intro x x' hxx
    have e1 := hpt 0 (by decide) x
    have e2 := hpt 0 (by decide) x'
    rw [hxx] at e1
    have := frameR_injective w M m (e1.trans e2.symm)
    exact emb_injective c (add_right_cancel this)
  refine ⟨ENNReal.ofReal |LinearMap.det L|, by simpa using hdet, ENNReal.ofReal_ne_top, fun d hd X => ?_⟩
  rw [planeArea, hset d hd X, measure_preimage_add_right, Measure.addHaar_image_linearMap]

theorem img_inter (w : ℕ → Bool) (M : ℕ → P) (m c : ℤ) (d : Z3) (H1 H2 : List HP) :
    frameR w M m '' ((fun p => p + castZ d) '' (emb c '' Poly (H1 ++ H2))) =
      frameR w M m '' ((fun p => p + castZ d) '' (emb c '' Poly H1)) ∩
        frameR w M m '' ((fun p => p + castZ d) '' (emb c '' Poly H2)) := by
  rw [Poly_append, image_inter (emb_injective c), image_inter (add_left_injective (castZ d)),
    image_inter (frameR_injective w M m)]

theorem share_frame (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) (d : Z3) (hd : sv d = 0) (e v : Z3) :
    planeArea m (frameR w M m '' ((fun p => p + castZ d) '' face3 (24 * dLo (letter w m)) e) ∩
        frameR w M m '' ((fun p => p + castZ d) '' face3 (24 * dLo (letter w m)) (e + v))) /
      planeArea m (frameR w M m '' ((fun p => p + castZ d) '' face3 (24 * dLo (letter w m)) e)) =
    volume (Poly (faceH (24 * dLo (letter w m)) e ++ faceH (24 * dLo (letter w m)) (e + v))) /
      volume (Poly (faceH (24 * dLo (letter w m)) e)) := by
  obtain ⟨k, hk0, hkt, hk⟩ := area_frame w M m
  rw [face3_emb, face3_emb, ← img_inter, hk d hd, hk d hd, ENNReal.mul_div_mul_left _ _ hk0 hkt]

/-! ### The reference shares, by the letter of the plane -/

/-- The share of the reference part across the plane. -/
noncomputable def refShare (b : Bool) (e v : Z3) : ENNReal :=
  volume (Poly (faceH (24 * dLo b) e ++ faceH (24 * dLo b) (e + v))) / volume (Poly (faceH (24 * dLo b) e))

theorem ref_lo (b : Bool) : (∃ v ∈ RB b false, refShare b (baseLo b false) v = 1 / 7) ∧
    (∃ v ∈ RB b false, refShare b (baseLo b false) v = 6 / 7) ∧
    ∀ v ∈ RB b false, refShare b (baseLo b false) v = 1 / 7 ∨ refShare b (baseLo b false) v = 6 / 7 := by
  cases b
  · refine ⟨⟨(0, -12, -12), by decide, ref_share_cH_0⟩, ⟨(6, -6, -6), by decide, ref_share_cH_1⟩, fun v hv => ?_⟩
    simp only [RB, touch_c_lo_H, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl ref_share_cH_0
    · exact Or.inr ref_share_cH_1
  · refine ⟨⟨(-6, -6, -18), by decide, ref_share_hH_0⟩, ⟨(6, -6, -6), by decide, ref_share_hH_1⟩, fun v hv => ?_⟩
    simp only [RB, touch_h_lo_H, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl ref_share_hH_0
    · exact Or.inr ref_share_hH_1

theorem ref_up (b : Bool) : (∃ v ∈ RC b true, refShare b (baseUp b true) v = 1 / 7) ∧
    (∃ v ∈ RC b true, refShare b (baseUp b true) v = 6 / 7) ∧
    ∀ v ∈ RC b true, refShare b (baseUp b true) v = 1 / 7 ∨ refShare b (baseUp b true) v = 6 / 7 := by
  cases b
  · refine ⟨⟨(0, 12, 12), by decide, ref_share_cUHI_1⟩, ⟨(-6, 6, 6), by decide, ref_share_cUHI_0⟩, fun v hv => ?_⟩
    simp only [RC, touch_c_up_HI, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ref_share_cUHI_0
    · exact Or.inl ref_share_cUHI_1
  · refine ⟨⟨(6, 6, 18), by decide, ref_share_hTHI_1⟩, ⟨(-6, 6, 6), by decide, ref_share_hTHI_0⟩, fun v hv => ?_⟩
    simp only [RC, touch_h_up_HI, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ref_share_hTHI_0
    · exact Or.inl ref_share_hTHI_1

theorem ref_seven_lo (b : Bool) :
    volume (Poly (faceH (24 * dLo b) (baseLo b false))) = 7 * volume (Poly (faceH (24 * dLo b) (baseLo b true))) := by
  cases b
  · exact ref_seven_cH
  · exact ref_seven_hH

theorem ref_seven_up (b : Bool) :
    volume (Poly (faceH (24 * dLo b) (baseUp b true))) = 7 * volume (Poly (faceH (24 * dLo b) (baseUp b false))) := by
  cases b
  · exact ref_seven_cUHI
  · exact ref_seven_hTHI

/-! ### Every word -/

/-- **Proposition 3, shares below the plane.** The pentagon face of an `H0` piece of layer `m` in its top plane meets the faces
there of the pieces touching it across the plane in the shares `1/7` and `6/7` of its area: both occur, and no other. -/
theorem prop3_shares_lo (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc)
    (hidx : idx t = m) :
    (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet w M t false) (pieceSet w M t' κ') ∧
      planeArea m (faceIn w M t false m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t false m) = 1 / 7) ∧
    (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet w M t false) (pieceSet w M t' κ') ∧
      planeArea m (faceIn w M t false m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t false m) = 6 / 7) ∧
    ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m + 1 → touches (pieceSet w M t false) (pieceSet w M t' κ') →
      planeArea m (faceIn w M t false m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t false m) = 1 / 7 ∨
      planeArea m (faceIn w M t false m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t false m) = 6 / 7 := by
  obtain ⟨d, hd, hF, hall, hex⟩ := faces_top w M hM m ht false hidx
  obtain ⟨h1, h6, hany⟩ := ref_lo (letter w m)
  refine ⟨?_, ?_, fun t' ht' κ' hj htch => ?_⟩
  · obtain ⟨v, hv, hR⟩ := h1
    obtain ⟨t', ht', κ', hj, htch, hF'⟩ := hex v hv
    exact ⟨t', ht', κ', hj, htch, by rw [hF, hF', share_frame w M m d hd]; exact hR⟩
  · obtain ⟨v, hv, hR⟩ := h6
    obtain ⟨t', ht', κ', hj, htch, hF'⟩ := hex v hv
    exact ⟨t', ht', κ', hj, htch, by rw [hF, hF', share_frame w M m d hd]; exact hR⟩
  · obtain ⟨v, hv, hF'⟩ := hall t' ht' κ' hj htch
    rw [hF, hF', share_frame w M m d hd]
    exact hany v hv

/-- **Proposition 3, shares above the plane.** The pentagon face of an `HI0` piece of layer `m + 1` in its bottom plane meets
the faces there of the pieces touching it across the plane in the shares `1/7` and `6/7` of its area: both occur, and no
other. -/
theorem prop3_shares_up (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc)
    (hidx : idx t = m + 1) :
    (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet w M t true) (pieceSet w M t' κ') ∧
      planeArea m (faceIn w M t true m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t true m) = 1 / 7) ∧
    (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet w M t true) (pieceSet w M t' κ') ∧
      planeArea m (faceIn w M t true m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t true m) = 6 / 7) ∧
    ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m → touches (pieceSet w M t true) (pieceSet w M t' κ') →
      planeArea m (faceIn w M t true m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t true m) = 1 / 7 ∨
      planeArea m (faceIn w M t true m ∩ faceIn w M t' κ' m) / planeArea m (faceIn w M t true m) = 6 / 7 := by
  obtain ⟨d, hd, hF, hall, hex⟩ := faces_bot w M hM m ht true hidx
  obtain ⟨h1, h6, hany⟩ := ref_up (letter w m)
  refine ⟨?_, ?_, fun t' ht' κ' hj htch => ?_⟩
  · obtain ⟨v, hv, hR⟩ := h1
    obtain ⟨t', ht', κ', hj, htch, hF'⟩ := hex v hv
    exact ⟨t', ht', κ', hj, htch, by rw [hF, hF', share_frame w M m d hd]; exact hR⟩
  · obtain ⟨v, hv, hR⟩ := h6
    obtain ⟨t', ht', κ', hj, htch, hF'⟩ := hex v hv
    exact ⟨t', ht', κ', hj, htch, by rw [hF, hF', share_frame w M m d hd]; exact hR⟩
  · obtain ⟨v, hv, hF'⟩ := hall t' ht' κ' hj htch
    rw [hF, hF', share_frame w M m d hd]
    exact hany v hv

/-- **Proposition 3, a pentagon has the area of seven triangles.** In the plane `x - y - z = 4m`, the top face of the `H0` piece
of a core lattice vector of layer `m` (a pentagon) has seven times the area of the top face of its `HI0` piece (a triangle),
and the bottom face of the `HI0` piece of layer `m + 1` (a pentagon) seven times that of its `H0` piece (a triangle). -/
theorem prop3_seven (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m → planeArea m (faceIn w M t false m) = 7 * planeArea m (faceIn w M t true m)) ∧
    (idx t = m + 1 → planeArea m (faceIn w M t true m) = 7 * planeArea m (faceIn w M t false m)) := by
  obtain ⟨k, -, -, hk⟩ := area_frame w M m
  refine ⟨fun hidx => ?_, fun hidx => ?_⟩
  · obtain ⟨d1, hd1, hF1, -⟩ := faces_top w M hM m ht false hidx
    obtain ⟨d2, hd2, hF2, -⟩ := faces_top w M hM m ht true hidx
    rw [hF1, hF2, face3_emb, face3_emb, hk d1 hd1, hk d2 hd2, ref_seven_lo, mul_left_comm]
  · obtain ⟨d1, hd1, hF1, -⟩ := faces_bot w M hM m ht true hidx
    obtain ⟨d2, hd2, hF2, -⟩ := faces_bot w M hM m ht false hidx
    rw [hF1, hF2, face3_emb, face3_emb, hk d1 hd1, hk d2 hd2, ref_seven_up, mul_left_comm]

end DictoStacking
