module

public import DictoStacking.ThreeGen

@[expose] public section

/-!
# Theorem 5 of paper #127: three heptahedra of the triangular bipyramid make one convex solid that fills space

* `three_solid_eq`: the union of the three heptahedra round the apex is the intersection `solidH` of eleven half-spaces;
  `three_solid_convex`: it is convex; `hepta_disjoint`: the three heptahedra have pairwise disjoint interiors.
* `three_solid_hull`, `three_solid_extreme`, `cornerZ_injective`: it is the convex hull of its fifteen corners, which are
  exactly its extreme points; `solidH_faces`, `faces_valid`, `face_sizes`, `face_equilateral`, `face_right`,
  `face_hexagon`, `edge_count`: its eleven faces (one nine-sided face, one equilateral triangle, three regular hexagons, six
  right triangles) and its 24 edges (pairs of corners on two common faces).
* `three_tiling` (Theorem 5 (b)): the copies `tile k t` (orientation `k`, lattice vector `t` of `lat12`, 12 times the fcc
  lattice) cover space and have pairwise disjoint interiors; each is moved by a motion keeping squared distances;
  `two_orientations`: the two copies in a period are not translates of each other.

With Claude (Anthropic).
-/

namespace DictoStacking

open Set

/-! ### Theorem 5 (a) -/

/-- **The union of the three heptahedra is the intersection of eleven half-spaces.** -/
theorem three_solid_eq : threeSolid = solidH := by
  ext ⟨x, y, z⟩
  simp only [threeSolid, Set.mem_iUnion, solidH, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, a, b, c, d, ha, hb, hc, hd, hs, hb', hc', hd', hp⟩
    fin_cases k <;>
    · simp [bipA, bipO, bipN] at hp
      obtain ⟨e1, e2, e3⟩ := hp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    rcases le_total z x with hzx | hxz
    · rcases le_total z y with hzy | hyz
      · -- z is least: the face A₀ A₁ N
        refine ⟨0, 1 - (x - z) / 18 - (y - z) / 18 - (x + y + z + 9) / 36, (x - z) / 18, (y - z) / 18,
          (x + y + z + 9) / 36, by linarith, by linarith, by linarith, by linarith, by ring, by linarith, by linarith,
          by linarith, ?_⟩
        ext <;> simp [bipA, bipO, bipN] <;> ring
      · -- y is least: the face A₂ A₀ N
        refine ⟨2, 1 - (z - y) / 18 - (x - y) / 18 - (x + y + z + 9) / 36, (z - y) / 18, (x - y) / 18,
          (x + y + z + 9) / 36, by linarith, by linarith, by linarith, by linarith, by ring, by linarith, by linarith,
          by linarith, ?_⟩
        ext <;> simp [bipA, bipO, bipN] <;> ring
    · rcases le_total x y with hxy | hyx
      · -- x is least: the face A₁ A₂ N
        refine ⟨1, 1 - (y - x) / 18 - (z - x) / 18 - (x + y + z + 9) / 36, (y - x) / 18, (z - x) / 18,
          (x + y + z + 9) / 36, by linarith, by linarith, by linarith, by linarith, by ring, by linarith, by linarith,
          by linarith, ?_⟩
        ext <;> simp [bipA, bipO, bipN] <;> ring
      · -- y is least
        refine ⟨2, 1 - (z - y) / 18 - (x - y) / 18 - (x + y + z + 9) / 36, (z - y) / 18, (x - y) / 18,
          (x + y + z + 9) / 36, by linarith, by linarith, by linarith, by linarith, by ring, by linarith, by linarith,
          by linarith, ?_⟩
        ext <;> simp [bipA, bipO, bipN] <;> ring

/-- **The solid is convex.** -/
theorem three_solid_convex : Convex ℝ threeSolid := by
  rw [three_solid_eq]
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ⟨x', y', z'⟩
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ a b ha hb hab
  simp only [solidH, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  dsimp only at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left i1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left i2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left i3 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left i4 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h5 ha, mul_le_mul_of_nonneg_left i5 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h6 ha, mul_le_mul_of_nonneg_left i6 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h7 ha, mul_le_mul_of_nonneg_left i7 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h8 ha, mul_le_mul_of_nonneg_left i8 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h9 ha, mul_le_mul_of_nonneg_left i9 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h10 ha, mul_le_mul_of_nonneg_left i10 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h11 ha, mul_le_mul_of_nonneg_left i11 hb]

/-- The heptahedron on the face `A_k A_{k+1} N` lies where the coordinate opposite `A_{k+2}` is least. -/
theorem hepta_sector0 (p : P) (hp : p ∈ hepta 0) : p.2.2 - p.1 ≤ 0 ∧ p.2.2 - p.2.1 ≤ 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, -, -, -, rfl⟩ := hp
  refine ⟨?_, ?_⟩ <;> simp [bipA, bipO, bipN] <;> linarith

theorem hepta_sector1 (p : P) (hp : p ∈ hepta 1) : p.1 - p.2.1 ≤ 0 ∧ p.1 - p.2.2 ≤ 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, -, -, -, rfl⟩ := hp
  refine ⟨?_, ?_⟩ <;> simp [bipA, bipO, bipN] <;> linarith

theorem hepta_sector2 (p : P) (hp : p ∈ hepta 2) : p.2.1 - p.2.2 ≤ 0 ∧ p.2.1 - p.1 ≤ 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, -, -, -, rfl⟩ := hp
  refine ⟨?_, ?_⟩ <;> simp [bipA, bipO, bipN] <;> linarith

/-- **The three heptahedra have pairwise disjoint interiors.** -/
theorem hepta_disjoint : Pairwise fun i j : Fin 3 => Disjoint (interior (hepta i)) (interior (hepta j)) := by
  have I : ∀ (k : Fin 3) (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (∀ p ∈ hepta k, a * p.1 + b * p.2.1 + c * p.2.2 ≤ 0) →
      ∀ p ∈ interior (hepta k), a * p.1 + b * p.2.1 + c * p.2.2 < 0 :=
    fun k a b c h hs p hp => interior_half_subset a b c 0 h (interior_mono (fun q hq => hs q hq) hp)
  have A := I 0 (-1) 0 1 (by norm_num) (fun p hp => by have := (hepta_sector0 p hp).1; linarith)
  have B := I 0 0 (-1) 1 (by norm_num) (fun p hp => by have := (hepta_sector0 p hp).2; linarith)
  have C := I 1 1 (-1) 0 (by norm_num) (fun p hp => by have := (hepta_sector1 p hp).1; linarith)
  have D := I 1 1 0 (-1) (by norm_num) (fun p hp => by have := (hepta_sector1 p hp).2; linarith)
  have E := I 2 0 1 (-1) (by norm_num) (fun p hp => by have := (hepta_sector2 p hp).1; linarith)
  have G := I 2 (-1) 1 0 (by norm_num) (fun p hp => by have := (hepta_sector2 p hp).2; linarith)
  intro i j hij
  rw [Set.disjoint_left]
  intro p hi hj
  fin_cases i <;> fin_cases j <;> simp at hij
  · have := A p hi; have := D p hj; linarith
  · have := B p hi; have := E p hj; linarith
  · have := A p hj; have := D p hi; linarith
  · have := C p hi; have := G p hj; linarith
  · have := B p hj; have := E p hi; linarith
  · have := C p hj; have := G p hi; linarith

/-- **The solid is the convex hull of its fifteen corners.** -/
theorem three_solid_hull : threeSolid = convexHull ℝ (Set.range solidCorner) := by
  rw [three_solid_eq]
  apply Set.Subset.antisymm
  · rintro ⟨x, y, z⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact solidH_sub_hull x y z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · refine convexHull_min ?_ (three_solid_eq ▸ three_solid_convex)
    rintro _ ⟨j, rfl⟩
    exact (corner_extreme j).1

/-- **The fifteen corners are exactly the extreme points of the solid.** -/
theorem three_solid_extreme : Set.extremePoints ℝ threeSolid = Set.range solidCorner := by
  apply Set.Subset.antisymm
  · rw [three_solid_hull]; exact extremePoints_convexHull_subset
  · rintro _ ⟨j, rfl⟩; rw [three_solid_eq]; exact corner_extreme j

theorem solidCorner_eq (j : Fin 15) : solidCorner j = toP (cornerZ j) := by
  fin_cases j <;> simp [solidCorner, cornerZ, toP]

theorem cornerZ_injective : Function.Injective cornerZ := by decide

/-- The eleven inequalities of `solidH` are those of `faceN`, `faceB`. -/
theorem solidH_faces : solidH = {p | ∀ i, ((faceN i).1 : ℝ) * p.1 + (faceN i).2.1 * p.2.1 + (faceN i).2.2 * p.2.2 ≤ faceB i} := by
  ext ⟨x, y, z⟩
  simp only [solidH, Set.mem_ofPred_eq, Fin.forall_fin_succ, faceN, faceB]
  simp only [Fin.isValue, Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every corner satisfies every face inequality. -/
theorem faces_valid : ∀ i j, dotZ (faceN i) (cornerZ j) ≤ faceB i := by decide

/-- The numbers of corners on the faces: one nine-sided face, one triangle, three hexagons, six triangles. -/
theorem face_sizes : (List.ofFn fun i => (faceCorners i).card) = [9, 3, 6, 6, 6, 3, 3, 3, 3, 3, 3] := by decide

/-- The triangle at the apex is equilateral. -/
theorem face_equilateral : ∀ u ∈ faceCorners 1, ∀ v ∈ faceCorners 1, ∀ u' ∈ faceCorners 1, ∀ v' ∈ faceCorners 1,
    u ≠ v → u' ≠ v' → sqdZ (cornerZ u) (cornerZ v) = sqdZ (cornerZ u') (cornerZ v') := by decide

/-- The six triangles at the base corners are right triangles. -/
theorem face_right : ∀ i : Fin 11, 5 ≤ i.1 → ∃ u ∈ faceCorners i, ∃ v ∈ faceCorners i, ∃ w ∈ faceCorners i,
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ sqdZ (cornerZ u) (cornerZ v) + sqdZ (cornerZ v) (cornerZ w) = sqdZ (cornerZ u) (cornerZ w) := by
  decide

/-- The three side faces are regular hexagons: their six corners lie at squared distance 72 from the centre (coordinates ×6),
and each has exactly two corners of the face at squared distance 72 (the sides equal the radius). -/
theorem face_hexagon : ∀ i : Fin 11, 2 ≤ i.1 → i.1 ≤ 4 →
    ∀ u ∈ faceCorners i,
      sqdZ (6 * (cornerZ u).1, 6 * (cornerZ u).2.1, 6 * (cornerZ u).2.2)
        (∑ j ∈ faceCorners i, (cornerZ j).1, ∑ j ∈ faceCorners i, (cornerZ j).2.1, ∑ j ∈ faceCorners i, (cornerZ j).2.2)
        = 36 * 72 ∧
      ((faceCorners i).filter fun v => sqdZ (cornerZ u) (cornerZ v) = 72).card = 2 := by
  decide

/-- **24 edges.** -/
theorem edge_count : edgeSet.card = 24 := by decide

/-! ### Theorem 5 (b) -/

theorem interior_solidH : interior solidH ⊆ solidHo := by
  intro p hp
  have H : ∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → (∀ q ∈ solidH, a * q.1 + b * q.2.1 + c * q.2.2 ≤ d) →
      a * p.1 + b * p.2.1 + c * p.2.2 < d :=
    fun a b c d h hs => interior_half_subset a b c d h (interior_mono (fun q hq => hs q hq) hp)
  have e1 := H (-1) (-1) (-1) 9 (by norm_num) (fun q ⟨h, _⟩ => by linarith)
  have e2 := H 1 1 1 15 (by norm_num) (fun q ⟨_, h, _⟩ => by linarith)
  have e3 := H (-1) 1 1 9 (by norm_num) (fun q ⟨_, _, h, _⟩ => by linarith)
  have e4 := H 1 (-1) 1 9 (by norm_num) (fun q ⟨_, _, _, h, _⟩ => by linarith)
  have e5 := H 1 1 (-1) 9 (by norm_num) (fun q ⟨_, _, _, _, h, _⟩ => by linarith)
  have e6 := H 1 (-1) 0 12 (by norm_num) (fun q ⟨_, _, _, _, _, h, _⟩ => by linarith)
  have e7 := H (-1) 1 0 12 (by norm_num) (fun q ⟨_, _, _, _, _, _, h, _⟩ => by linarith)
  have e8 := H 0 1 (-1) 12 (by norm_num) (fun q ⟨_, _, _, _, _, _, _, h, _⟩ => by linarith)
  have e9 := H 0 (-1) 1 12 (by norm_num) (fun q ⟨_, _, _, _, _, _, _, _, h, _⟩ => by linarith)
  have e10 := H 1 0 (-1) 12 (by norm_num) (fun q ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => by linarith)
  have e11 := H (-1) 0 1 12 (by norm_num) (fun q ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- The motion of a copy as a homeomorphism. -/
def motH (k : Bool) (t : ℤ × ℤ × ℤ) : P ≃ₜ P where
  toFun p := mot k p + toP t
  invFun q := minv k (q - toP t)
  left_inv p := by simp only [add_sub_cancel_right, minv_mot]
  right_inv q := by simp only [mot_minv, sub_add_cancel]
  continuous_toFun := by cases k <;> simp only [mot] <;> fun_prop
  continuous_invFun := by cases k <;> simp only [minv] <;> fun_prop

theorem mem_tile (k : Bool) (t : ℤ × ℤ × ℤ) (q : P) : q ∈ tile k t ↔ minv k (q - toP t) ∈ solidH := by
  rw [← three_solid_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa only [add_sub_cancel_right, minv_mot] using hp
  · intro h; exact ⟨_, h, by simp only [mot_minv, sub_add_cancel]⟩

theorem mem_interior_tile (k : Bool) (t : ℤ × ℤ × ℤ) (q : P) (hq : q ∈ interior (tile k t)) :
    minv k (q - toP t) ∈ solidHo := by
  have e : tile k t = motH k t '' threeSolid := rfl
  rw [e, ← (motH k t).image_interior] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have : minv k ((motH k t) p - toP t) = p := (motH k t).left_inv p
  rw [this]
  exact interior_solidH (three_solid_eq ▸ hp)

/-- **Two copies overlapping in interior points are the same copy.** -/
theorem sep (k k' : Bool) (a b c : ℤ) (q : P) (h : minv k q ∈ solidHo)
    (h' : minv k' (q - toP (latZ a b c)) ∈ solidHo) : k = k' ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨x, y, z⟩ := q
  cases k <;> cases k' <;>
  · simp only [minv, toP, latZ, solidHo, Set.mem_ofPred_eq, Prod.mk_sub_mk] at h h'
    push_cast at h'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := h'
    have hb1 : (b : ℝ) < 2 := by linarith
    have hb2 : (-2 : ℝ) < b := by linarith
    have hc1 : (c : ℝ) < 2 := by linarith
    have hc2 : (-2 : ℝ) < c := by linarith
    have hx1 : ((24 * a + 12 * b + 12 * c : ℤ) : ℝ) < 36 := by push_cast; linarith
    have hx2 : (-36 : ℝ) < ((24 * a + 12 * b + 12 * c : ℤ) : ℝ) := by push_cast; linarith
    have hb1' : b < 2 := by exact_mod_cast hb1
    have hb2' : -2 < b := by exact_mod_cast hb2
    have hc1' : c < 2 := by exact_mod_cast hc1
    have hc2' : -2 < c := by exact_mod_cast hc2
    have hx1' : 24 * a + 12 * b + 12 * c < 36 := by exact_mod_cast hx1
    have hx2' : -36 < 24 * a + 12 * b + 12 * c := by exact_mod_cast hx2
    have ha1 : a < 3 := by omega
    have ha2 : -3 < a := by omega
    clear hb1 hb2 hc1 hc2 hx1 hx2 hx1' hx2'
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | exact ⟨rfl, rfl, rfl, rfl⟩ | (exfalso; simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11; linarith)

/-- **Theorem 5 (b).** The copies cover space, two copies with distinct indices have disjoint interiors, and each copy is
moved by a motion keeping squared distances. -/
theorem three_tiling :
    (∀ p : P, ∃ t ∈ lat12, ∃ k : Bool, p ∈ tile k t) ∧
    (∀ (k k' : Bool) (t t' : ℤ × ℤ × ℤ), t ∈ lat12 → t' ∈ lat12 → (k, t) ≠ (k', t') →
      Disjoint (interior (tile k t)) (interior (tile k' t'))) ∧
    (∀ (k : Bool) (p q : P), sq (mot k p - mot k q) = sq (p - q)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    set a0 := ⌊(x - y - z) / 24⌋
    set b0 := ⌊y / 12⌋
    set c0 := ⌊z / 12⌋
    have fa1 := Int.floor_le ((x - y - z) / 24)
    have fa2 := Int.lt_floor_add_one ((x - y - z) / 24)
    have fb1 := Int.floor_le (y / 12)
    have fb2 := Int.lt_floor_add_one (y / 12)
    have fc1 := Int.floor_le (z / 12)
    have fc2 := Int.lt_floor_add_one (z / 12)
    obtain ⟨k, a, b, c, h⟩ := cover_D (x - 24 * a0 - 12 * b0 - 12 * c0) (y - 12 * b0) (z - 12 * c0)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨latZ (a0 + a) (b0 + b) (c0 + c), (lat12_iff _).2 ⟨_, _, _, rfl⟩, k, (mem_tile _ _ _).2 ?_⟩
    convert h using 2
    simp only [toP, latZ, Prod.mk_sub_mk, Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
  · intro k k' t t' ht ht' hne
    rw [Set.disjoint_left]
    intro q hq hq'
    obtain ⟨a1, b1, c1, rfl⟩ := (lat12_iff t).1 ht
    obtain ⟨a2, b2, c2, rfl⟩ := (lat12_iff t').1 ht'
    have h1 := mem_interior_tile k _ q hq
    have h2 := mem_interior_tile k' _ q hq'
    have e : q - toP (latZ a2 b2 c2) = (q - toP (latZ a1 b1 c1)) - toP (latZ (a2 - a1) (b2 - b1) (c2 - c1)) := by
      obtain ⟨x, y, z⟩ := q
      simp only [toP, latZ, Prod.mk_sub_mk, Prod.mk.injEq]
      push_cast
      refine ⟨by ring, by ring, by ring⟩
    rw [e] at h2
    obtain ⟨rfl, ha, hb, hc⟩ := sep k k' _ _ _ _ h1 h2
    apply hne
    have : a2 = a1 := by omega
    have : b2 = b1 := by omega
    have : c2 = c1 := by omega
    subst a2 b2 c2; rfl
  · intro k p q
    obtain ⟨x, y, z⟩ := p; obtain ⟨x', y', z'⟩ := q
    cases k <;> simp only [mot, sq, Prod.mk_sub_mk] <;> ring

/-- **Two orientations.** The copy in orientation `true` is not a translate of the copy in orientation `false`. -/
theorem two_orientations : ¬ ∃ v : P, tile true (0, 0, 0) = (· + v) '' tile false (0, 0, 0) := by
  rintro ⟨v, hv⟩
  have m1 : ((16 : ℝ), (10 : ℝ), (2 : ℝ)) ∈ tile false (0, 0, 0) := by
    rw [mem_tile]; simp only [minv, toP, solidH, Set.mem_ofPred_eq, Prod.mk_sub_mk]; norm_num
  have m2 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ tile false (0, 0, 0) := by
    rw [mem_tile]; simp only [minv, toP, solidH, Set.mem_ofPred_eq, Prod.mk_sub_mk]; norm_num
  have n1 : ((16 : ℝ), (10 : ℝ), (2 : ℝ)) + v ∈ tile true (0, 0, 0) := by rw [hv]; exact ⟨_, m1, rfl⟩
  have n2 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) + v ∈ tile true (0, 0, 0) := by rw [hv]; exact ⟨_, m2, rfl⟩
  rw [mem_tile] at n1 n2
  obtain ⟨v1, v2, v3⟩ := v
  simp only [minv, toP, solidH, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk_sub_mk] at n1 n2
  push_cast at n1 n2
  obtain ⟨a1, a2, -⟩ := n1
  obtain ⟨b1, b2, -⟩ := n2
  linarith

theorem solidHo_sub : solidHo ⊆ solidH := fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
  ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le, h9.le, h10.le, h11.le⟩

theorem isOpen_solidHo : IsOpen solidHo := by
  simp only [solidHo, Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem interior_tile_of (k : Bool) (t : ℤ × ℤ × ℤ) (q : P) (h : minv k (q - toP t) ∈ solidHo) :
    q ∈ interior (tile k t) := by
  have e : tile k t = motH k t '' threeSolid := rfl
  rw [e, ← (motH k t).image_interior]
  refine ⟨(motH k t).symm q, ?_, (motH k t).apply_symm_apply q⟩
  rw [three_solid_eq]
  exact interior_maximal solidHo_sub isOpen_solidHo h

/-- **Control.** A copy shifted by one unit overlaps a copy of the tiling in interior points. -/
theorem shift_control : ¬ Disjoint (interior (tile false (1, 0, 0))) (interior (tile true (24, 0, 0))) := by
  rw [Set.not_disjoint_iff]
  refine ⟨((339 / 26 : ℝ), (1 / 13 : ℝ), (-11 / 26 : ℝ)), interior_tile_of _ _ _ ?_, interior_tile_of _ _ _ ?_⟩ <;>
  · simp only [minv, toP, solidHo, Set.mem_ofPred_eq, Prod.mk_sub_mk]; norm_num

end DictoStacking
