module

public import DictoStacking.Stacking

@[expose] public section

/-!
# Theorem 5 of paper #127: the three heptahedra of the triangular bipyramid (definitions and tools)

The integer model of the paper's proof of Theorem 5 (b): the regular tetrahedron with apex `N = (9, 9, 9)` and base corners
`A₀ = (9, -9, -9)`, `A₁ = (-9, 9, -9)`, `A₂ = (-9, -9, 9)` (edge `18√2`) and its mirror image in the base plane form the
triangular bipyramid; its centre `O = (-3, -3, -3)` is the centroid of the shared face. The heptahedron `hepta k` is the cone
from `O` over the face `A_k A_{k+1} N` (the convex combinations of `O, A_k, A_{k+1}, N`) with each of the three face corners cut
off a third of the way along its edges (its weight at most `2/3`). `threeSolid` is the union of the three heptahedra round the
apex `N`, left in place; `solidH` is the intersection of eleven half-spaces; `solidHo` its strict version.

The motions `mot false` (the half turn about the `z`-axis, then a translation) and `mot true` (the half turn about the axis
`(1, -1, 0)`, then a translation) and their inverses `minv`; `latR a b c` is the vector `a (24,0,0) + b (12,12,0) + c (12,0,12)`
of the period lattice (12 times the fcc lattice).

Tools: `interior_half_subset` (a point inside a closed half-space with a nonzero normal lies in the open half-space),
`hull_of4` (a convex combination of four points of a set lies in its convex hull), `tight_eq` (a supporting inequality
tight at an inner point of a segment is tight at both ends).

With Claude (Anthropic).
-/

namespace DictoStacking

open Set

/-- The apex `N`. -/
def bipN : P := (9, 9, 9)
/-- The three corners of the shared face. -/
def bipA : Fin 3 → P := ![(9, -9, -9), (-9, 9, -9), (-9, -9, 9)]
/-- The centre of the bipyramid (the centroid of the shared face). -/
def bipO : P := (-3, -3, -3)

/-- The heptahedron on the face `A_k A_{k+1} N`. -/
def hepta (k : Fin 3) : Set P :=
  {p | ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧ b ≤ 2 / 3 ∧ c ≤ 2 / 3 ∧ d ≤ 2 / 3 ∧
    p = a • bipO + b • bipA k + c • bipA (k + 1) + d • bipN}

/-- The three heptahedra round the apex `N`, left in place. -/
def threeSolid : Set P := ⋃ k, hepta k

/-- Eleven half-spaces: the base plane, the cut at the apex, the three side faces, six cuts at the base corners. -/
def solidH : Set P :=
  {p | -9 ≤ p.1 + p.2.1 + p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 15 ∧ -p.1 + p.2.1 + p.2.2 ≤ 9 ∧ p.1 - p.2.1 + p.2.2 ≤ 9 ∧
    p.1 + p.2.1 - p.2.2 ≤ 9 ∧ p.1 - p.2.1 ≤ 12 ∧ p.2.1 - p.1 ≤ 12 ∧ p.2.1 - p.2.2 ≤ 12 ∧ p.2.2 - p.2.1 ≤ 12 ∧
    p.1 - p.2.2 ≤ 12 ∧ p.2.2 - p.1 ≤ 12}

/-- The strict inequalities. -/
def solidHo : Set P :=
  {p | -9 < p.1 + p.2.1 + p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 15 ∧ -p.1 + p.2.1 + p.2.2 < 9 ∧ p.1 - p.2.1 + p.2.2 < 9 ∧
    p.1 + p.2.1 - p.2.2 < 9 ∧ p.1 - p.2.1 < 12 ∧ p.2.1 - p.1 < 12 ∧ p.2.1 - p.2.2 < 12 ∧ p.2.2 - p.2.1 < 12 ∧
    p.1 - p.2.2 < 12 ∧ p.2.2 - p.1 < 12}

/-- The fifteen corners of the solid. -/
def solidCorner : Fin 15 → P :=
  ![(-9, -3, 3), (-9, 3, -3), (-7, -7, 5), (-7, 5, -7), (-3, -9, 3), (-3, -3, 9), (-3, 3, -9), (-3, 9, -3), (3, -9, -3), (3, -3, -9), (3, 3, 9), (3, 9, 3), (5, -7, -7), (9, -3, -3), (9, 3, 3)]

/-- The two motions. -/
def mot : Bool → P → P
  | false, p => (9 - p.1, 3 - p.2.1, p.2.2 - 3)
  | true, p => (-9 - p.2.1, -3 - p.1, 3 - p.2.2)

/-- Their inverses. -/
def minv : Bool → P → P
  | false, q => (9 - q.1, 3 - q.2.1, q.2.2 + 3)
  | true, q => (-3 - q.2.1, -9 - q.1, 3 - q.2.2)

theorem minv_mot (k : Bool) (p : P) : minv k (mot k p) = p := by
  obtain ⟨x, y, z⟩ := p; cases k <;> simp only [mot, minv, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem mot_minv (k : Bool) (q : P) : mot k (minv k q) = q := by
  obtain ⟨x, y, z⟩ := q; cases k <;> simp only [mot, minv, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The period lattice: 12 times the fcc lattice. -/
def lat12 : Set (ℤ × ℤ × ℤ) := {t | 12 ∣ t.1 ∧ 12 ∣ t.2.1 ∧ 12 ∣ t.2.2 ∧ 24 ∣ t.1 + t.2.1 + t.2.2}

/-- An integer vector as a point. -/
def toP (t : ℤ × ℤ × ℤ) : P := ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ))

/-- The copy of the solid at the lattice vector `t`, in orientation `k`. -/
def tile (k : Bool) (t : ℤ × ℤ × ℤ) : Set P := (fun p => mot k p + toP t) '' threeSolid

/-- The lattice vector `a (24,0,0) + b (12,12,0) + c (12,0,12)`. -/
def latZ (a b c : ℤ) : ℤ × ℤ × ℤ := (24 * a + 12 * b + 12 * c, 12 * b, 12 * c)

theorem lat12_iff (t : ℤ × ℤ × ℤ) : t ∈ lat12 ↔ ∃ a b c : ℤ, t = latZ a b c := by
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨s, hs⟩⟩
    refine ⟨(u - v - w) / 2, v, w, ?_⟩
    obtain ⟨x, y, z⟩ := t
    simp only at hu hv hw hs
    have h2 : 2 ∣ u - v - w := ⟨s - v - w, by omega⟩
    obtain ⟨m, hm⟩ := h2
    have : (u - v - w) / 2 = m := by omega
    simp only [latZ, Prod.mk.injEq, this]; omega
  · rintro ⟨a, b, c, rfl⟩
    simp only [lat12, latZ, Set.mem_ofPred_eq]
    exact ⟨⟨2 * a + b + c, by ring⟩, ⟨b, by ring⟩, ⟨c, by ring⟩, ⟨a + b + c, by ring⟩⟩

/-! ### The faces as integer data -/

/-- The corners as integer points. -/
def cornerZ : Fin 15 → ℤ × ℤ × ℤ :=
  ![(-9, -3, 3), (-9, 3, -3), (-7, -7, 5), (-7, 5, -7), (-3, -9, 3), (-3, -3, 9), (-3, 3, -9), (-3, 9, -3), (3, -9, -3), (3, -3, -9), (3, 3, 9), (3, 9, 3), (5, -7, -7), (9, -3, -3), (9, 3, 3)]

/-- The eleven faces `⟪n, p⟫ ≤ b`, in the order of `solidH`: the base (nine-sided), the cut at the apex (equilateral
triangle), the three side faces (hexagons), the six cuts at the base corners (right triangles). -/
def faceN : Fin 11 → ℤ × ℤ × ℤ :=
  ![(-1, -1, -1), (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1), (1, -1, 0), (-1, 1, 0), (0, 1, -1), (0, -1, 1),
    (1, 0, -1), (-1, 0, 1)]
def faceB : Fin 11 → ℤ := ![9, 15, 9, 9, 9, 12, 12, 12, 12, 12, 12]

def dotZ (n v : ℤ × ℤ × ℤ) : ℤ := n.1 * v.1 + n.2.1 * v.2.1 + n.2.2 * v.2.2

/-- Squared distance of integer points. -/
def sqdZ (u v : ℤ × ℤ × ℤ) : ℤ := (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2

/-- The corners on face `i`. -/
def faceCorners (i : Fin 11) : Finset (Fin 15) := Finset.univ.filter fun j => dotZ (faceN i) (cornerZ j) = faceB i

/-- The edges: pairs of corners lying together on two faces. -/
def edgeSet : Finset (Fin 15 × Fin 15) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ ∃ i i' : Fin 11, i < i' ∧ e.1 ∈ faceCorners i ∧ e.2 ∈ faceCorners i ∧
    e.1 ∈ faceCorners i' ∧ e.2 ∈ faceCorners i'

/-! ### Tools -/

/-- A point inside a closed half-space with a nonzero normal lies in the open half-space. -/
theorem interior_half_subset (a b c d : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    interior {p : P | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d} ⊆ {p | a * p.1 + b * p.2.1 + c * p.2.2 < d} := by
  intro p hp
  have hle : a * p.1 + b * p.2.1 + c * p.2.2 ≤ d := interior_subset (s := {p : P | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d}) hp
  by_contra hlt
  have heq : a * p.1 + b * p.2.1 + c * p.2.2 = d := le_antisymm hle (not_lt.1 hlt)
  set g : ℝ → P := fun e => p + e • ((a, b, c) : P) with hg
  have gc : Continuous g := by fun_prop
  have g0 : g 0 = p := by simp [g]
  have hn : {p : P | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d} ∈ nhds (g 0) := by
    rw [g0]; exact mem_interior_iff_mem_nhds.1 hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (gc.continuousAt.preimage_mem_nhds hn)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have h2 := hball hmem
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h2
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases h with h | h | h <;> positivity
  nlinarith

/-- A convex combination of four points of a set lies in its convex hull. -/
theorem hull_of4 (X : Set P) {u v w s : P} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) (hs : s ∈ X) {p : P}
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1)
    (hp : p = a • u + b • v + c • w + d • s) : p ∈ convexHull ℝ X := by
  have h := (convex_convexHull ℝ X).sum_mem (t := Finset.univ) (w := ![a, b, c, d]) (z := ![u, v, w, s])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc, hd])
    (by simp [Fin.sum_univ_four, hsum])
    (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
  rw [hp]; simpa [Fin.sum_univ_four, add_assoc] using h

/-- A supporting inequality tight at an inner point of a segment is tight at both ends. -/
theorem tight_eq (α β γ e : ℝ) {p q v : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv : a • p + b • q = v) (hp : α * p.1 + β * p.2.1 + γ * p.2.2 ≤ e) (hq : α * q.1 + β * q.2.1 + γ * q.2.2 ≤ e)
    (hve : α * v.1 + β * v.2.1 + γ * v.2.2 = e) :
    α * p.1 + β * p.2.1 + γ * p.2.2 = e ∧ α * q.1 + β * q.2.1 + γ * q.2.2 = e := by
  subst hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hve
  have h1 : a * (e - (α * p.1 + β * p.2.1 + γ * p.2.2)) + b * (e - (α * q.1 + β * q.2.1 + γ * q.2.2)) = 0 := by
    linear_combination (e) * hab - hve
  have h2 := mul_nonneg ha.le (sub_nonneg.2 hp)
  have h3 := mul_nonneg hb.le (sub_nonneg.2 hq)
  have h4 : a * (e - (α * p.1 + β * p.2.1 + γ * p.2.2)) = 0 := by linarith
  have h5 : b * (e - (α * q.1 + β * q.2.1 + γ * q.2.2)) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h ha.ne'
  rcases mul_eq_zero.1 h5 with h' | h'
  · exact absurd h' hb.ne'
  constructor <;> linarith

end DictoStacking
