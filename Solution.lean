module

public import Mathlib
public import DictoStacking

@[expose] public section

/-!
# The regular heptahedron in every diamond stacking (DICTO, paper #127): proofs

The same definitions and statements as `Challenge.lean`, with proofs transferred from the library `DictoStacking` (namespaces
`DictoStacking` and `DictoBonds`, whose definitions are copies of these; `gw_eq` and the bridges after it link the recursive
`gw`).

Source: DICTO, One Piece in Every Diamond Stacking, paper #127, Version 1, 4 December 2026,
DICTO DOI: 10.5281/zenodo.24816786: Proposition 1, Theorem 2, Proposition 3, Proposition 4 and Theorem 5.

The piece `H0` is the regular tetrahedron `O = (0,0,0), X₁ = (3,3,0), X₂ = (3,0,3), X₃ = (0,3,3)` with its three corners `Xᵢ`
cut off a third of the way along the edges (Conway and Torquato's heptahedron); `HI0` is its point reflection through
`(2,2,2)`. Their translates by the lattice `fcc` tile space (the regular tiling); the cores (truncated tetrahedra) sit on the
diamond network.

* Proposition 1 (`free_planes`, ...): no piece crosses a plane `x - y - z = 4m` (nor the two other such families); every
  plane `x + y + z = c` cuts a piece.
* The turn `rot`: 60° about the direction `(1, -1, -1)`.
* Theorem 2 (a) (`word_tiling`): for every word `w` in c and h (`true` = h), turning everything above each h plane
  `x - y - z = 4n` (`n ≥ 1`) by 60° about the line through `M n` gives a tiling by copies of the piece. The piece at the lattice
  vector `t` is moved by `gZ w M (idx t)`.
* Theorem 2 (b), (c), for every word whose axes are diamond bonds crossing their planes (`axesOK`): every core has exactly four
  bonded cores (`four_bonds`); across every bond the facing hexagons coincide (`hexagons`); every corner of a small tetrahedron is
  a corner of exactly one other (`corners`); the bonds across a plane are eclipsed at h and staggered at c (`letters_across`),
  the bonds inside a layer are staggered (`letters_inside`). Points of a piece are given by integer offsets `o` (coordinates ×6)
  from its core centre; `piece_offsets` checks the offset tables against the piece.
* Proposition 3 (`prop3_h`, `prop3_c`): in a layer plane (`faceIn`: the points of a piece in the plane `x - y - z = 4m`)
  the triangle of a piece meets the face of the piece touching it across the plane: whole (the same set) at an h plane, inside
  it at a c plane.
  Areas (`planeArea`: in the coordinates `(y, z)` of the plane): a pentagon face meets the faces across the plane in the
  shares `1/7` and `6/7` of its area (`prop3_shares_lo`, `prop3_shares_up`) and has the area of seven triangles
  (`prop3_seven`).
* Proposition 4: in the contact network (`contactGraph`: pieces joined when they touch along a positive area) every piece has
  ten neighbours (`ten_contacts`, `ten_neighbours`); the number of pieces at distance 2 and the numbers of closed walks of
  lengths 3 and 4 (`counts`) take only six sets of values (`prop4_b`), decided by the letters of the four planes nearest the
  piece (`prop4_c_local`, `prop4_c_own_h`, `prop4_c_own_c`, `prop4_c_regular`).
* Two-sided words (`w : ℤ → Bool`, one letter for every plane, e.g. the bi-infinite Fibonacci word): slab 1 stays, the layers
  above each h plane are turned and those below are turned back (`G2`, `two_sided_rule`); a word c at every plane `m ≤ 0` gives
  the one-sided motions (`two_sided_extends`); everything above any plane `s = -4K` is one rigid copy of the part above `s = 0`
  of a one-sided word, letter by letter (`window_copy`); and Theorem 2 (`word_tiling2`, `four_bonds2`, `hexagons2`, `corners2`,
  `letters_across2`, `letters_inside2`), Proposition 3 (`prop3_h2`, `prop3_c2`) and Proposition 4 (`ten_neighbours2`,
  `prop4_b2`, `prop4_c_local2`, `prop4_c_own_h2`, `prop4_c_own_c2`, `prop4_c_regular2`) hold for every two-sided word.
* Theorem 5, in the integer model of the paper's proof (`bip_model`): the union `threeSolid` of the three heptahedra `hepta k`
  of the triangular bipyramid round the apex is the intersection `solidH` of eleven half-spaces (`three_solid_eq`), convex
  (`three_solid_convex`), with pairwise disjoint interiors of the heptahedra (`hepta_disjoint`), the convex hull of its fifteen
  corners, exactly its extreme points (`three_solid_hull`, `three_solid_extreme`, `corners_int`); faces and edges as integer
  data (`solidH_faces`, `faces_valid`, `face_sizes`, `face_equilateral`, `face_right`, `face_hexagon`, `edge_count`); its
  volume, 1728 in the model and `2√2/27` at edge 1 (`three_solid_volume`, `three_solid_volume_unit`); its copies `tile k t` in two orientations at the vectors of `lat12` tile space (`three_tiling`, `two_orientations`); a copy
  shifted by one unit overlaps (`shift_control`).

With Claude (Anthropic).
-/

namespace HeptaStacking

abbrev P := ℝ × ℝ × ℝ

/-- The four face forms; `f2 = x - y - z` is the layer coordinate `s`. -/
def f1 (p : P) : ℝ := p.1 + p.2.1 + p.2.2
def f2 (p : P) : ℝ := p.1 - p.2.1 - p.2.2
def f3 (p : P) : ℝ := -p.1 + p.2.1 - p.2.2
def f4 (p : P) : ℝ := -p.1 - p.2.1 + p.2.2

/-- The regular heptahedron (Conway and Torquato): seven half-spaces (3 triangles, 3 pentagons, 1 hexagon). -/
def H0 : Set P := {p | f1 p ≤ 6 ∧ f2 p ≤ 0 ∧ f3 p ≤ 0 ∧ f4 p ≤ 0 ∧ -f2 p ≤ 4 ∧ -f3 p ≤ 4 ∧ -f4 p ≤ 4}
/-- Its point reflection through `(2, 2, 2)`. -/
def HI0 : Set P := {p | -f1 p ≤ -6 ∧ f2 p ≤ 0 ∧ f3 p ≤ 0 ∧ f4 p ≤ 0 ∧ -f2 p ≤ 4 ∧ -f3 p ≤ 4 ∧ -f4 p ≤ 4}
/-- Open pieces: the strict inequalities. -/
def H0o : Set P := {p | f1 p < 6 ∧ f2 p < 0 ∧ f3 p < 0 ∧ f4 p < 0 ∧ -f2 p < 4 ∧ -f3 p < 4 ∧ -f4 p < 4}
def HI0o : Set P := {p | -f1 p < -6 ∧ f2 p < 0 ∧ f3 p < 0 ∧ f4 p < 0 ∧ -f2 p < 4 ∧ -f3 p < 4 ∧ -f4 p < 4}

/-- The translation lattice: even vectors with coordinate sum divisible by 4. -/
def fcc : Set (ℤ × ℤ × ℤ) := {t | Even t.1 ∧ Even t.2.1 ∧ Even t.2.2 ∧ (4 : ℤ) ∣ t.1 + t.2.1 + t.2.2}

def shift (p : P) (t : ℤ × ℤ × ℤ) : P := (p.1 - t.1, p.2.1 - t.2.1, p.2.2 - t.2.2)

/-- The turn by 60° about the direction `(1, -1, -1)`: the matrix `½ I + ½ [N]ₓ + ⅙ N Nᵀ`, `N = (1, -1, -1)`. -/
noncomputable def rot (p : P) : P :=
  ((2 * p.1 + p.2.1 - 2 * p.2.2) / 3, (-2 * p.1 + 2 * p.2.1 - p.2.2) / 3, (p.1 + 2 * p.2.1 + 2 * p.2.2) / 3)

/-- Its inverse (the transpose). -/
noncomputable def rotInv (p : P) : P :=
  ((2 * p.1 - 2 * p.2.1 + p.2.2) / 3, (p.1 + 2 * p.2.1 + 2 * p.2.2) / 3, (-2 * p.1 - p.2.1 + 2 * p.2.2) / 3)

/-- The squared length. -/
def sq (p : P) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The turn about the line through `M` along `(1, -1, -1)`. -/
noncomputable def turn (M p : P) : P := M + rot (p - M)
noncomputable def turnInv (M p : P) : P := M + rotInv (p - M)

/-- The turn as a bijection of space. -/
noncomputable def turnEquiv (M : P) : P ≃ P where
  toFun := turn M
  invFun := turnInv M
  left_inv p := by
    obtain ⟨x, y, z⟩ := p; obtain ⟨a, b, c⟩ := M
    simp only [turn, turnInv, rot, rotInv, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq, Prod.mk_add_mk,
      Prod.mk_sub_mk]; refine ⟨?_, ?_, ?_⟩ <;> ring
  right_inv p := by
    obtain ⟨x, y, z⟩ := p; obtain ⟨a, b, c⟩ := M
    simp only [turn, turnInv, rot, rotInv, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq, Prod.mk_add_mk,
      Prod.mk_sub_mk]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The slab index of a lattice vector: `x - y - z = 4 · idx`. -/
def idx (t : ℤ × ℤ × ℤ) : ℤ := (t.1 - t.2.1 - t.2.2) / 4

/-- The motions for a word `w` (`true` = h) and axes through `M n`: `gw n` is the product of the turns at the h planes
`s = 4k`, `1 ≤ k ≤ n`. -/
noncomputable def gw (w : ℕ → Bool) (M : ℕ → P) : ℕ → P ≃ P
  | 0 => Equiv.refl P
  | n + 1 => if w (n + 1) then (turnEquiv (M (n + 1))).trans (gw w M n) else gw w M n

/-- The motion of the layer between `s = 4(m - 1)` and `s = 4m`: identity for `m ≤ 1`, else `gw (m - 1)`. -/
noncomputable def gZ (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) : P ≃ P := gw w M (m - 1).toNat

/-! ## Integer points (coordinates ×6) and the pieces of the tiling of a word -/

abbrev Z3 := ℤ × ℤ × ℤ

/-- The layer coordinate of an integer point. -/
def sv (q : Z3) : ℤ := q.1 - q.2.1 - q.2.2
/-- The core centres of the H pieces of the regular tiling, scaled by 6. -/
def isH (q : Z3) : Prop := q.1 % 12 = 9 ∧ q.2.1 % 12 = 9 ∧ q.2.2 % 12 = 9 ∧ (q.1 + q.2.1 + q.2.2 - 27) % 24 = 0

/-- The point of space with coordinates `e / 6`. -/
noncomputable def unscale (e : Z3) : P := ((e.1 : ℝ) / 6, (e.2.1 : ℝ) / 6, (e.2.2 : ℝ) / 6)

/-- Core vertex offsets of an H piece and of an HI piece (from the core centre, ×6), and the corners of the small
tetrahedron. -/
def OH : List Z3 := [(-9, -3, -3), (-9, 3, 3), (-3, -9, -3), (-3, -3, -9), (-3, 3, 9), (-3, 9, 3), (3, -9, 3), (3, -3, 9), (3, 3, -9), (3, 9, -3), (9, -3, 3), (9, 3, -3)]
def OHI : List Z3 := [(9, 3, 3), (9, -3, -3), (3, 9, 3), (3, 3, 9), (3, -3, -9), (3, -9, -3), (-3, 9, -3), (-3, 3, -9), (-3, -3, 9), (-3, -9, 3), (-9, 3, -3), (-9, -3, 3)]
def SH : List Z3 := [(-9, -9, -9), (-3, -3, -9), (-3, -9, -3), (-9, -3, -3)]
def SHI : List Z3 := [(9, 9, 9), (3, 3, 9), (3, 9, 3), (9, 3, 3)]

/-- `Y i = 6 Xᵢ / 3`. -/
def Y1 : Z3 := (6, 6, 0)
def Y2 : Z3 := (6, 0, 6)
def Y3 : Z3 := (0, 6, 6)

/-- The letter of the plane `s = 4m` (planes `m ≤ 0` are c). -/
def letter (w : ℕ → Bool) (m : ℤ) : Bool := decide (1 ≤ m) && w m.toNat

/-- `9` for an H piece, `15` for an HI piece: the core centre `(b, b, b) / 6` of the piece at the origin. -/
def bk : Bool → ℤ
  | true => 15
  | false => 9

/-- The core centre of the piece at the lattice vector `t`, scaled by 6. -/
def bZ (t : ℤ × ℤ × ℤ) (κ : Bool) : Z3 := (6 * t.1 + bk κ, 6 * t.2.1 + bk κ, 6 * t.2.2 + bk κ)

/-- The point at offset `o / 6` from the core centre of the piece `(t, κ)` of `H0 + t` (`κ = false`) or `HI0 + t`
(`κ = true`), moved with its layer: a point of the tiling of the word. -/
noncomputable def ptw (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (o : Z3) : P :=
  gZ w M (idx t) (unscale (bZ t κ + o))

/-- The core centres of the tiling of the word. -/
noncomputable def cores (w : ℕ → Bool) (M : ℕ → P) : Set P := {x | ∃ t ∈ fcc, ∃ κ : Bool, x = ptw w M t κ 0}

/-- The core vertices of a piece (12, a truncated tetrahedron). -/
def offV (κ : Bool) : List Z3 := if κ then OHI else OH
/-- The corners of its small tetrahedron. -/
def offS (κ : Bool) : List Z3 := if κ then SHI else SH
noncomputable def verts (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) : List P := (offV κ).map (ptw w M t κ)

/-- The axes are diamond bonds crossing their planes: `M n` is the middle of the bond from an H core at `s = 4n - 3/2` along
`(1, -1, -1)`. -/
def axesOK (w : ℕ → Bool) (M : ℕ → P) : Prop :=
  ∀ n : ℕ, 1 ≤ n → w n = true → ∃ p : Z3, isH p ∧ sv p = 24 * (n : ℤ) - 9 ∧ M n = unscale (p + (3, -3, -3))

noncomputable def dotR (a b : P) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

open Classical in
/-- The points of `L` furthest along the direction from `x` to `y`. -/
noncomputable def facingR (L : List P) (x y : P) : List P :=
  L.filter (fun p => decide (∀ p' ∈ L, dotR (p' - x) (y - x) ≤ dotR (p - x) (y - x)))

/-! ## Bridges to the library

`gw` is defined by structural recursion, which does not unfold on a variable; these equalities let each theorem be transferred
from the library by rewriting, the remaining definitions agreeing by unfolding. -/

theorem gw_eq (w : ℕ → Bool) (M : ℕ → P) (n : ℕ) : gw w M n = DictoStacking.gw w M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gw, DictoStacking.gw, ih]
    try rfl

theorem gZ_eq (w : ℕ → Bool) (M : ℕ → P) (m : ℤ) : gZ w M m = DictoStacking.gZ w M m := gw_eq w M _

theorem bk_eq (κ : Bool) : bk κ = DictoStacking.bk κ := by cases κ <;> rfl

theorem ptw_eq (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (o : Z3) :
    ptw w M t κ o = DictoStacking.ptw w M t κ o := by
  unfold ptw DictoStacking.ptw
  rw [gZ_eq]
  try unfold bZ DictoStacking.bZ
  try rw [bk_eq]
  try rfl

theorem cores_eq (w : ℕ → Bool) (M : ℕ → P) : cores w M = DictoStacking.cores w M := by
  unfold cores DictoStacking.cores
  simp only [ptw_eq]
  try rfl

theorem verts_eq (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) : verts w M t κ = DictoStacking.verts w M t κ := by
  unfold verts DictoStacking.verts
  have h : ptw w M t κ = DictoStacking.ptw w M t κ := funext (ptw_eq w M t κ)
  rw [h]
  try rfl

/-! ## Proposition 1: free planes -/

/-- **Proposition 1 (free planes).** The piece at lattice vector `t` lies in the slab `s(t) - 4 ≤ s ≤ s(t)`, and `s(t)` is a
multiple of 4: no piece crosses a plane `x - y - z = 4m`. -/
theorem free_planes {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) {p : P} (hp : shift p t ∈ H0 ∨ shift p t ∈ HI0) :
    (4 : ℤ) ∣ t.1 - t.2.1 - t.2.2 ∧
      ((t.1 - t.2.1 - t.2.2 : ℤ) : ℝ) - 4 ≤ f2 p ∧ f2 p ≤ ((t.1 - t.2.1 - t.2.2 : ℤ) : ℝ) := by
  exact DictoStacking.free_planes ht hp

/-- The same for `-x + y - z`. -/
theorem free_planes_f3 {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) {p : P} (hp : shift p t ∈ H0 ∨ shift p t ∈ HI0) :
    (4 : ℤ) ∣ -t.1 + t.2.1 - t.2.2 ∧
      ((-t.1 + t.2.1 - t.2.2 : ℤ) : ℝ) - 4 ≤ f3 p ∧ f3 p ≤ ((-t.1 + t.2.1 - t.2.2 : ℤ) : ℝ) := by
  exact DictoStacking.free_planes_f3 ht hp

/-- The same for `-x - y + z`. -/
theorem free_planes_f4 {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) {p : P} (hp : shift p t ∈ H0 ∨ shift p t ∈ HI0) :
    (4 : ℤ) ∣ -t.1 - t.2.1 + t.2.2 ∧
      ((-t.1 - t.2.1 + t.2.2 : ℤ) : ℝ) - 4 ≤ f4 p ∧ f4 p ≤ ((-t.1 - t.2.1 + t.2.2 : ℤ) : ℝ) := by
  exact DictoStacking.free_planes_f4 ht hp

/-- **No free plane across `(1,1,1)`**: every plane `x + y + z = c` passes through the inside of some piece. -/
theorem no_free_plane_f1 (c : ℝ) : ∃ t ∈ fcc, ∃ p : P, shift p t ∈ H0o ∧ f1 p = c := by
  exact DictoStacking.no_free_plane_f1 c

/-! ## The turn -/

/-- The turn fixes its axis `(1, -1, -1)`. -/
theorem rot_axis : rot (1, -1, -1) = (1, -1, -1) := by
  exact DictoStacking.rot_axis

/-- The turn keeps the layer coordinate `s = x - y - z`. -/
theorem f2_rot (p : P) : f2 (rot p) = f2 p := by
  exact DictoStacking.f2_rot p

/-- The turn keeps lengths. -/
theorem sq_rot (p : P) : sq (rot p) = sq p := by
  exact DictoStacking.sq_rot p

/-- Six turns are the identity, three are not: the turn is by 60°. -/
theorem rot_six (p : P) : rot (rot (rot (rot (rot (rot p))))) = p := by
  exact DictoStacking.rot_six p

theorem rot_three_ne : rot (rot (rot (1, 0, 0))) ≠ (1, 0, 0) := by
  exact DictoStacking.rot_three_ne

/-! ## Theorem 2 (a): every word gives a tiling -/

/-- **Theorem 2 (a).** For every word in c and h and every choice of axes, the turned pieces cover space, their open pieces do
not overlap, and each is moved by a motion keeping squared distances (an exact copy of `H0` or `HI0`). -/
theorem word_tiling (w : ℕ → Bool) (M : ℕ → P) :
    (∀ p : P, ∃ t ∈ fcc, shift ((gZ w M (idx t)).symm p) t ∈ H0 ∨ shift ((gZ w M (idx t)).symm p) t ∈ HI0) ∧
    (∀ (p : P) (t s : ℤ × ℤ × ℤ), t ∈ fcc → s ∈ fcc →
      (shift ((gZ w M (idx t)).symm p) t ∈ H0o → shift ((gZ w M (idx s)).symm p) s ∈ H0o → t = s) ∧
      (shift ((gZ w M (idx t)).symm p) t ∈ HI0o → shift ((gZ w M (idx s)).symm p) s ∈ HI0o → t = s) ∧
      ¬ (shift ((gZ w M (idx t)).symm p) t ∈ H0o ∧ shift ((gZ w M (idx s)).symm p) s ∈ HI0o)) ∧
    (∀ (m : ℤ) (p q : P), sq (gZ w M m p - gZ w M m q) = sq (p - q)) := by
  simp only [gZ_eq]
  exact DictoStacking.word_tiling w M

/-! ## Theorem 2 (b), (c): every word -/

/-- **The offset tables.** The 12 core vertices of `H0` are the points at one and two thirds along the six edges of the
tetrahedron (`Xᵢ/3`, `2Xᵢ/3`, `(2Xᵢ + Xⱼ)/3`); the small tetrahedron's corners are `O` and the `Xᵢ/3`; the point reflection
`HI0` (core centre `(15,15,15)`) has the negated offsets. Each of these points lies in `H0` (or `HI0`). -/
theorem piece_offsets :
    (OH.map ((9, 9, 9) + ·)).Perm [Y1, Y2, Y3, Y1 + Y1, Y2 + Y2, Y3 + Y3, Y1 + Y1 + Y2, Y1 + Y1 + Y3, Y2 + Y2 + Y1,
      Y2 + Y2 + Y3, Y3 + Y3 + Y1, Y3 + Y3 + Y2] ∧
    SH.map ((9, 9, 9) + ·) = [0, Y1, Y2, Y3] ∧ OHI = OH.map (- ·) ∧ SHI = SH.map (- ·) ∧
    (∀ o ∈ OH ++ SH, unscale ((9, 9, 9) + o) ∈ H0) ∧ (∀ o ∈ OHI ++ SHI, unscale ((15, 15, 15) + o) ∈ HI0) := by
  exact DictoStacking.piece_offsets

/-- **Four bonds.** Every core of the tiling of the word has exactly four cores at the bond distance `√3`. -/
theorem four_bonds (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {x : P} (hx : x ∈ cores w M) :
    ∃ L : List P, L.length = 4 ∧ L.Nodup ∧ ∀ y, (y ∈ cores w M ∧ sq (y - x) = 3) ↔ y ∈ L := by
  rw [cores_eq] at hx ⊢
  exact DictoStacking.four_bonds w M hM hx

/-- **Whole shared hexagons.** Across every bond, the six core vertices of each end facing the other end are the same six
points. -/
theorem hexagons (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {t t' : ℤ × ℤ × ℤ} (ht : t ∈ fcc) (ht' : t' ∈ fcc)
    (κ κ' : Bool) (hb : sq (ptw w M t' κ' 0 - ptw w M t κ 0) = 3) :
    (facingR (verts w M t κ) (ptw w M t κ 0) (ptw w M t' κ' 0)).length = 6 ∧
    (facingR (verts w M t κ) (ptw w M t κ 0) (ptw w M t' κ' 0)).Perm
      (facingR (verts w M t' κ') (ptw w M t' κ' 0) (ptw w M t κ 0)) := by
  simp only [ptw_eq, verts_eq] at hb ⊢
  exact DictoStacking.hexagons w M hM ht ht' κ κ' hb

/-- **Corners in pairs.** Every corner of the small tetrahedron of every piece is a corner of the small tetrahedron of exactly
one other piece. -/
theorem corners (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) (κ : Bool) {o : Z3}
    (ho : o ∈ offS κ) :
    ∃ t' ∈ fcc, ∃ κ' : Bool, (t', κ') ≠ (t, κ) ∧ (∃ o' ∈ offS κ', ptw w M t' κ' o' = ptw w M t κ o) ∧
      ∀ t'' ∈ fcc, ∀ κ'' : Bool, ∀ o'' ∈ offS κ'', ptw w M t'' κ'' o'' = ptw w M t κ o →
        (t'', κ'') = (t, κ) ∨ (t'', κ'') = (t', κ') := by
  simp only [ptw_eq]
  exact DictoStacking.corners w M hM ht κ ho

/-- **The letters across a plane.** Let `x`–`y` be a bond across the plane `s = 4m`, `a` another neighbour of `x` and `b`
another neighbour of `y`. If the letter of the plane is h, `|a - b|²` is `25/3` or `49/3` (eclipsed); if it is c, `11` or `19`
(staggered). -/
theorem letters_across (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) {x y a b : P}
    (hx : x ∈ cores w M) (hy : y ∈ cores w M) (hxy : sq (y - x) = 3) (hpl : f2 x < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 y)
    (ha : a ∈ cores w M) (hax : sq (a - x) = 3) (hay : a ≠ y)
    (hb : b ∈ cores w M) (hby : sq (b - y) = 3) (hbx : b ≠ x) :
    (letter w m = true → sq (a - b) = 25 / 3 ∨ sq (a - b) = 49 / 3) ∧
    (letter w m = false → sq (a - b) = 11 ∨ sq (a - b) = 19) := by
  rw [cores_eq] at hx hy ha hb
  exact DictoStacking.letters_across w M hM m hx hy hxy hpl ha hax hay hb hby hbx

/-- **Bonds inside a layer are staggered.** For a bond whose ends are not separated by a plane `s = 4m`, `a` another neighbour
of `x` and `b` another neighbour of `y`: `|a - b|²` is `11` or `19`, in every word. -/
theorem letters_inside (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {x y a b : P}
    (hx : x ∈ cores w M) (hy : y ∈ cores w M) (hxy : sq (y - x) = 3)
    (hin : ∀ m : ℤ, ¬ (f2 x < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 y) ∧ ¬ (f2 y < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 x))
    (ha : a ∈ cores w M) (hax : sq (a - x) = 3) (hay : a ≠ y)
    (hb : b ∈ cores w M) (hby : sq (b - y) = 3) (hbx : b ≠ x) :
    sq (a - b) = 11 ∨ sq (a - b) = 19 := by
  rw [cores_eq] at hx hy ha hb
  exact DictoStacking.letters_inside w M hM hx hy hxy hin ha hax hay hb hby hbx

/-! ## Proposition 4 (a): every piece touches exactly ten pieces -/

/-- Three points not on a line: `4 |u|² |v|² - (2 u·v)² ≠ 0` for `u = b - a`, `v = c - a`, written with squared distances. -/
def noncol (a b c : P) : Prop :=
  4 * sq (b - a) * sq (c - a) - (sq (b - a) + sq (c - a) - sq (c - b)) ^ 2 ≠ 0

/-- Two sets touch along a positive area: three common points not on a line (for two convex pieces, their intersection is
convex, so this is a common region of positive area). -/
def touches (A B : Set P) : Prop :=
  ∃ a b c : P, a ∈ A ∧ a ∈ B ∧ b ∈ A ∧ b ∈ B ∧ c ∈ A ∧ c ∈ B ∧ noncol a b c

/-- The piece at the lattice vector `t` (`H0 + t`, or `HI0 + t` for `κ = true`), moved with its layer. -/
noncomputable def pieceSet (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) : Set P :=
  {p | shift ((gZ w M (idx t)).symm p) t ∈ (if κ then HI0 else H0)}

theorem pieceSet_eq (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) :
    pieceSet w M t κ = DictoStacking.pieceSet w M t κ := by
  unfold pieceSet DictoStacking.pieceSet
  rw [gZ_eq]
  try rfl

/-- **Proposition 4 (a).** In the tiling of every word whose axes are crossing bonds, every piece touches exactly ten pieces
along a positive area; they are listed by their cores. -/
theorem ten_contacts (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) (κ : Bool) :
    ∃ L : List P, L.length = 10 ∧ L.Nodup ∧ ∀ t' ∈ fcc, ∀ κ' : Bool,
      ((t', κ') ≠ (t, κ) ∧ touches (pieceSet w M t κ) (pieceSet w M t' κ')) ↔ ptw w M t' κ' 0 ∈ L := by
  simp only [pieceSet_eq, ptw_eq]
  exact DictoStacking.ten_contacts w M hM ht κ

/-! ## Proposition 4 (b), (c): the contact network hears the four nearest planes -/

/-- The pieces of the tiling: a lattice vector of `fcc` and a kind (`true` = the point reflection `HI0`). -/
abbrev Piece := {q : (ℤ × ℤ × ℤ) × Bool // q.1 ∈ fcc}

/-- **The contact network** of the tiling of `w`: two pieces are joined when they touch along a positive area. -/
noncomputable def contactGraph (w : ℕ → Bool) (M : ℕ → P) : SimpleGraph Piece where
  Adj a b := a ≠ b ∧ touches (pieceSet w M a.1.1 a.1.2) (pieceSet w M b.1.1 b.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.2
    exact ⟨a, b, c, h2, h1, h4, h3, h6, h5, h7⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- At the piece `x`: (the number of pieces at network distance 2, the number of closed walks of length 3, of length 4). -/
noncomputable def counts (w : ℕ → Bool) (M : ℕ → P) (x : Piece) : ℕ × ℕ × ℕ :=
  ({y | (contactGraph w M).dist x y = 2}.ncard,
    {p : (contactGraph w M).Walk x x | p.length = 3}.ncard,
    {p : (contactGraph w M).Walk x x | p.length = 4}.ncard)

theorem contactGraph_eq (w : ℕ → Bool) (M : ℕ → P) : contactGraph w M = DictoStacking.contactGraph w M := by
  ext a b
  show (a ≠ b ∧ touches (pieceSet w M a.1.1 a.1.2) (pieceSet w M b.1.1 b.1.2)) ↔ _
  rw [pieceSet_eq, pieceSet_eq]
  rfl

theorem counts_eq (w : ℕ → Bool) (M : ℕ → P) (x : Piece) : counts w M x = DictoStacking.counts w M x := by
  unfold counts DictoStacking.counts
  rw [contactGraph_eq]
  rfl

/-- **Proposition 4 (a), as a graph.** Every piece has exactly ten neighbours in the contact network. -/
theorem ten_neighbours (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (x : Piece) :
    ((contactGraph w M).neighborSet x).ncard = 10 := by
  rw [contactGraph_eq]; exact DictoStacking.ten_neighbours w M hM x

/-- **Proposition 4 (b).** At every piece of every stacking the counts take one of six sets of values. -/
theorem prop4_b (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (x : Piece) :
    counts w M x ∈ ([(33, 18, 334), (34, 18, 332), (38, 16, 316), (38, 20, 302), (39, 16, 314), (43, 18, 286)] :
      List (ℕ × ℕ × ℕ)) := by
  rw [counts_eq]; exact DictoStacking.prop4_b w M hM x

/-- **Proposition 4 (c): the four nearest planes decide.** Two pieces of the same kind, in any two stackings, whose own two
planes and the next plane on each side have the same letters, have the same counts. -/
theorem prop4_c_local (w w' : ℕ → Bool) (M M' : ℕ → P) (hM : axesOK w M) (hM' : axesOK w' M') (x x' : Piece)
    (hk : x.1.2 = x'.1.2) (h0 : letter w (idx x.1.1 - 2) = letter w' (idx x'.1.1 - 2))
    (h1 : letter w (idx x.1.1 - 1) = letter w' (idx x'.1.1 - 1)) (h2 : letter w (idx x.1.1) = letter w' (idx x'.1.1))
    (h3 : letter w (idx x.1.1 + 1) = letter w' (idx x'.1.1 + 1)) : counts w M x = counts w' M' x' := by
  rw [counts_eq, counts_eq]; exact DictoStacking.prop4_c_local w w' M M' hM hM' x x' hk h0 h1 h2 h3

/-- **Proposition 4 (c).** If one of the piece's own two planes is h, the piece does not have the regular set. -/
theorem prop4_c_own_h (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (x : Piece)
    (h : letter w (idx x.1.1 - 1) = true ∨ letter w (idx x.1.1) = true) : counts w M x ≠ (33, 18, 334) := by
  rw [counts_eq]; exact DictoStacking.prop4_c_own_h w M hM x h

/-- **Proposition 4 (c).** If both own planes are c: the regular set or `(34, 18, 332)`, the latter exactly when the next plane
on the piece's side is h (above for an `H0` piece, below for an `HI0` piece). -/
theorem prop4_c_own_c (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (x : Piece)
    (h1 : letter w (idx x.1.1 - 1) = false) (h2 : letter w (idx x.1.1) = false) :
    (counts w M x = (33, 18, 334) ∨ counts w M x = (34, 18, 332)) ∧
    (counts w M x = (34, 18, 332) ↔
      (if x.1.2 then letter w (idx x.1.1 - 2) else letter w (idx x.1.1 + 1)) = true) := by
  rw [counts_eq]; exact DictoStacking.prop4_c_own_c w M hM x h1 h2

/-- **Proposition 4 (c).** Both pieces at a lattice vector have the regular set exactly when the four nearest planes are c. -/
theorem prop4_c_regular (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (∀ κ : Bool, counts w M ⟨(t, κ), ht⟩ = (33, 18, 334)) ↔
      (letter w (idx t - 2) = false ∧ letter w (idx t - 1) = false ∧ letter w (idx t) = false ∧
        letter w (idx t + 1) = false) := by
  simp only [counts_eq]; exact DictoStacking.prop4_c_regular w M hM ht

/-! ## Proposition 3: the faces in a layer plane -/

/-- The points of the piece `(t, κ)` in the plane `x - y - z = 4m`: its face in that plane. -/
noncomputable def faceIn (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (m : ℤ) : Set P :=
  {p | p ∈ pieceSet w M t κ ∧ f2 p = 4 * m}

theorem faceIn_eq (w : ℕ → Bool) (M : ℕ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (m : ℤ) :
    faceIn w M t κ m = DictoStacking.faceIn w M t κ m := by
  unfold faceIn DictoStacking.faceIn
  rw [pieceSet_eq]
  try rfl

/-- **Proposition 3, h plane.** At an h plane `x - y - z = 4m` the triangles meet whole: the face of an `HI0` piece of layer `m`
in its top plane is the face there of the piece touching it across the plane, and the face of an `H0` piece of layer `m + 1` in
its bottom plane is the face there of the piece touching it across the plane; such a piece exists. -/
theorem prop3_h (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) (hm : letter w m = true)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet w M t true) (pieceSet w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m + 1 → touches (pieceSet w M t true) (pieceSet w M t' κ') →
        faceIn w M t true m = faceIn w M t' κ' m) ∧
    (idx t = m + 1 →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet w M t false) (pieceSet w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m → touches (pieceSet w M t false) (pieceSet w M t' κ') →
        faceIn w M t false m = faceIn w M t' κ' m) := by
  simp only [faceIn_eq, pieceSet_eq]
  exact DictoStacking.prop3_h w M hM m hm ht

/-- **Proposition 3, c plane.** At a c plane `x - y - z = 4m` a triangle lies on the face across the plane: the face of an `HI0`
piece of layer `m` in its top plane lies inside the face there of the piece touching it across the plane, and the face of an
`H0` piece of layer `m + 1` in its bottom plane lies inside the face there of the piece touching it across the plane; such a
piece exists. -/
theorem prop3_c (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) (hm : letter w m = false)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet w M t true) (pieceSet w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m + 1 → touches (pieceSet w M t true) (pieceSet w M t' κ') →
        faceIn w M t true m ⊆ faceIn w M t' κ' m) ∧
    (idx t = m + 1 →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet w M t false) (pieceSet w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m → touches (pieceSet w M t false) (pieceSet w M t' κ') →
        faceIn w M t false m ⊆ faceIn w M t' κ' m) := by
  simp only [faceIn_eq, pieceSet_eq]
  exact DictoStacking.prop3_c w M hM m hm ht

/-- The area of a set in the plane `x - y - z = 4m`, measured in the coordinates `(y, z)` of the plane (the point
`(4m + y + z, y, z)`); the true area is `√3` times it, so shares of areas are the same. -/
noncomputable def planeArea (m : ℤ) (S : Set P) : ENNReal :=
  MeasureTheory.volume ((fun q : ℝ × ℝ => (4 * (m : ℝ) + q.1 + q.2, q.1, q.2)) ⁻¹' S)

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
  simp only [faceIn_eq, pieceSet_eq]
  exact DictoStacking.prop3_shares_lo w M hM m ht hidx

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
  simp only [faceIn_eq, pieceSet_eq]
  exact DictoStacking.prop3_shares_up w M hM m ht hidx

/-- **Proposition 3, a pentagon has the area of seven triangles.** The top face of the `H0` piece of a core lattice vector of
layer `m` (a pentagon) has seven times the area of the top face of its `HI0` piece (a triangle), and the bottom face of the
`HI0` piece of layer `m + 1` (a pentagon) seven times that of its `H0` piece (a triangle). -/
theorem prop3_seven (w : ℕ → Bool) (M : ℕ → P) (hM : axesOK w M) (m : ℤ) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m → planeArea m (faceIn w M t false m) = 7 * planeArea m (faceIn w M t true m)) ∧
    (idx t = m + 1 → planeArea m (faceIn w M t true m) = 7 * planeArea m (faceIn w M t false m)) := by
  simp only [faceIn_eq, pieceSet_eq]
  exact DictoStacking.prop3_seven w M hM m ht

/-! ## Two-sided words: every bi-infinite stacking

A two-sided word `w : ℤ → Bool` (`true` = h) has a letter for every plane `x - y - z = 4m`, `m ∈ ℤ`, and axes `M : ℤ → P`. The
layer between `s = 0` and `s = 4` (slab 1) stays; at every h plane the layers above are turned by 60° about the line through
`M m` along `(1, -1, -1)` and the layers below by the inverse turn. -/

/-- The motions of the slabs above slab 1: `gUp n` (slab `n + 1`) is the product of the turns at the h planes `1, …, n`. -/
noncomputable def gUp (w : ℤ → Bool) (M : ℤ → P) : ℕ → P ≃ P
  | 0 => Equiv.refl P
  | n + 1 => if w ((n : ℤ) + 1) then (turnEquiv (M ((n : ℤ) + 1))).trans (gUp w M n) else gUp w M n

/-- The motions of the slabs below slab 1: `gDn n` (slab `1 - n`) is the product of the inverse turns at the h planes
`0, -1, …, 1 - n`. -/
noncomputable def gDn (w : ℤ → Bool) (M : ℤ → P) : ℕ → P ≃ P
  | 0 => Equiv.refl P
  | n + 1 => if w (-(n : ℤ)) then (turnEquiv (M (-(n : ℤ)))).symm.trans (gDn w M n) else gDn w M n

/-- The motion of slab `m` (between the planes `s = 4(m - 1)` and `s = 4m`) for the two-sided word `w` with axes `M`. -/
noncomputable def G2 (w : ℤ → Bool) (M : ℤ → P) (m : ℤ) : P ≃ P :=
  if 1 ≤ m then gUp w M (m - 1).toNat else gDn w M (1 - m).toNat

/-- The point at offset `o / 6` from the core centre of the piece `(t, κ)`, moved with its layer. -/
noncomputable def ptw2 (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (o : Z3) : P :=
  G2 w M (idx t) (unscale (bZ t κ + o))

/-- The core centres of the tiling of the two-sided word. -/
noncomputable def cores2 (w : ℤ → Bool) (M : ℤ → P) : Set P := {x | ∃ t ∈ fcc, ∃ κ : Bool, x = ptw2 w M t κ 0}

noncomputable def verts2 (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) : List P := (offV κ).map (ptw2 w M t κ)

/-- The axes are diamond bonds crossing their planes, at every h plane `m ∈ ℤ`. -/
def axesOK2 (w : ℤ → Bool) (M : ℤ → P) : Prop :=
  ∀ n : ℤ, w n = true → ∃ p : Z3, isH p ∧ sv p = 24 * n - 9 ∧ M n = unscale (p + (3, -3, -3))

/-- The piece at the lattice vector `t`, moved with its layer. -/
noncomputable def pieceSet2 (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) : Set P :=
  {p | shift ((G2 w M (idx t)).symm p) t ∈ (if κ then HI0 else H0)}

/-- The points of the piece `(t, κ)` in the plane `x - y - z = 4m`. -/
noncomputable def faceIn2 (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (m : ℤ) : Set P :=
  {p | p ∈ pieceSet2 w M t κ ∧ f2 p = 4 * m}

/-- The contact network of the tiling of the two-sided word. -/
noncomputable def contactGraph2 (w : ℤ → Bool) (M : ℤ → P) : SimpleGraph Piece where
  Adj a b := a ≠ b ∧ touches (pieceSet2 w M a.1.1 a.1.2) (pieceSet2 w M b.1.1 b.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.2
    exact ⟨a, b, c, h2, h1, h4, h3, h6, h5, h7⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- At the piece `x`: (pieces at network distance 2, closed walks of length 3, of length 4). -/
noncomputable def counts2 (w : ℤ → Bool) (M : ℤ → P) (x : Piece) : ℕ × ℕ × ℕ :=
  ({y | (contactGraph2 w M).dist x y = 2}.ncard,
    {p : (contactGraph2 w M).Walk x x | p.length = 3}.ncard,
    {p : (contactGraph2 w M).Walk x x | p.length = 4}.ncard)

/-- The window: the one-sided word read from the plane `-K` on, the shift by `K` planes up (a lattice vector with
`x - y - z = 4K`, and the same point in space), the axes moved up with it, and the rigid motion `Psi` that carries the part
above `s = 0` of the one-sided tiling to the part above `s = -4K` of the two-sided one. -/
def uK (w : ℤ → Bool) (K : ℕ) (n : ℕ) : Bool := w ((n : ℤ) - K)
def VK (K : ℕ) : ℤ × ℤ × ℤ := (0, -2 * (K : ℤ), -2 * (K : ℤ))
noncomputable def vK (K : ℕ) : P := (0, -2 * (K : ℝ), -2 * (K : ℝ))
noncomputable def MK (M : ℤ → P) (K : ℕ) (n : ℕ) : P := M ((n : ℤ) - K) + vK K
noncomputable def Psi (w : ℤ → Bool) (M : ℤ → P) (K : ℕ) (y : P) : P := G2 w M (1 - K) (y - vK K)

/-! Bridges for the two-sided words: `gUp`, `gDn` are recursive, as `gw` (`gw_eq`). -/

theorem gUp_eq (w : ℤ → Bool) (M : ℤ → P) (n : ℕ) : gUp w M n = DictoStacking.gUp w M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gUp, DictoStacking.gUp, ih]
    try rfl

theorem gDn_eq (w : ℤ → Bool) (M : ℤ → P) (n : ℕ) : gDn w M n = DictoStacking.gDn w M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gDn, DictoStacking.gDn, ih]
    try rfl

theorem G2_eq (w : ℤ → Bool) (M : ℤ → P) (m : ℤ) : G2 w M m = DictoStacking.G2 w M m := by
  unfold G2 DictoStacking.G2
  simp only [gUp_eq, gDn_eq]
  try rfl

theorem ptw2_eq (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (o : Z3) :
    ptw2 w M t κ o = DictoStacking.ptw2 w M t κ o := by
  unfold ptw2 DictoStacking.ptw2
  rw [G2_eq]
  try unfold bZ DictoStacking.bZ
  try rw [bk_eq]
  try rfl

theorem cores2_eq (w : ℤ → Bool) (M : ℤ → P) : cores2 w M = DictoStacking.cores2 w M := by
  unfold cores2 DictoStacking.cores2
  simp only [ptw2_eq]
  try rfl

theorem verts2_eq (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) :
    verts2 w M t κ = DictoStacking.verts2 w M t κ := by
  unfold verts2 DictoStacking.verts2
  have h : ptw2 w M t κ = DictoStacking.ptw2 w M t κ := funext (ptw2_eq w M t κ)
  rw [h]
  try rfl

theorem pieceSet2_eq (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) :
    pieceSet2 w M t κ = DictoStacking.pieceSet2 w M t κ := by
  unfold pieceSet2 DictoStacking.pieceSet2
  rw [G2_eq]
  try rfl

theorem faceIn2_eq (w : ℤ → Bool) (M : ℤ → P) (t : ℤ × ℤ × ℤ) (κ : Bool) (m : ℤ) :
    faceIn2 w M t κ m = DictoStacking.faceIn2 w M t κ m := by
  unfold faceIn2 DictoStacking.faceIn2
  rw [pieceSet2_eq]
  try rfl

theorem contactGraph2_eq (w : ℤ → Bool) (M : ℤ → P) : contactGraph2 w M = DictoStacking.contactGraph2 w M := by
  ext a b
  show (a ≠ b ∧ touches (pieceSet2 w M a.1.1 a.1.2) (pieceSet2 w M b.1.1 b.1.2)) ↔ _
  rw [pieceSet2_eq, pieceSet2_eq]
  rfl

theorem counts2_eq (w : ℤ → Bool) (M : ℤ → P) (x : Piece) : counts2 w M x = DictoStacking.counts2 w M x := by
  unfold counts2 DictoStacking.counts2
  rw [contactGraph2_eq]
  rfl

theorem Psi_eq (w : ℤ → Bool) (M : ℤ → P) (K : ℕ) (y : P) : Psi w M K y = DictoStacking.Psi w M K y := by
  unfold Psi DictoStacking.Psi
  rw [G2_eq]
  try rfl

/-- **The rule at every plane.** Slab 1 stays, and across every plane `s = 4m`, `m ∈ ℤ`, the motion changes by the turn about
`M m` exactly when the letter is h. -/
theorem two_sided_rule (w : ℤ → Bool) (M : ℤ → P) :
    G2 w M 1 = Equiv.refl P ∧
    ∀ m : ℤ, G2 w M (m + 1) = if w m = true then (turnEquiv (M m)).trans (G2 w M m) else G2 w M m := by
  refine ⟨?_, fun m => ?_⟩
  · simp [G2, gUp]
  · simp only [G2_eq]
    exact DictoStacking.G2_succ w M m

/-- **One-sided words are two-sided words.** A two-sided word that is c at every plane `m ≤ 0` has the motions of the
one-sided word `n ↦ w n` in every slab. -/
theorem two_sided_extends (w : ℤ → Bool) (M : ℤ → P) (hc : ∀ n : ℤ, n ≤ 0 → w n = false) (m : ℤ) :
    G2 w M m = gZ (fun n : ℕ => w n) (fun n : ℕ => M n) m := by
  rw [G2_eq, gZ_eq]
  have h1 : (fun n : ℕ => w n) = DictoStacking.uK w 0 := funext fun n => by simp [DictoStacking.uK]
  have h2 : (fun n : ℕ => M n) = DictoStacking.MK M 0 := funext fun n => by
    simp [DictoStacking.MK, DictoStacking.vK_zero]
  have h := DictoStacking.G2_extends w M hc m
  rw [← h1, ← h2] at h
  exact h

/-- **The window lemma.** For every `K`: `Psi` keeps squared distances and lowers `s` by `4K`; the axes of the one-sided word
`uK w K` are crossing bonds when those of `w` are; every piece of the two-sided word in a slab `m ≥ 1 - K` is the `Psi` image of
the piece at `t + VK K` (slab `m + K`) of the tiling of `uK w K`; and the letter of every plane `m ≥ 1 - K` is the letter of the
plane `m + K` there. -/
theorem window_copy (w : ℤ → Bool) (M : ℤ → P) (K : ℕ) :
    (∀ a b : P, sq (Psi w M K a - Psi w M K b) = sq (a - b)) ∧
    (∀ y : P, f2 (Psi w M K y) = f2 y - 4 * (K : ℝ)) ∧
    (axesOK2 w M → axesOK (uK w K) (MK M K)) ∧
    (∀ t : ℤ × ℤ × ℤ, 1 - (K : ℤ) ≤ idx t → ∀ κ : Bool,
      (t ∈ fcc → t + VK K ∈ fcc) ∧ idx (t + VK K) = idx t + K ∧
      pieceSet2 w M t κ = Psi w M K '' pieceSet (uK w K) (MK M K) (t + VK K) κ) ∧
    (∀ m : ℤ, 1 - (K : ℤ) ≤ m → letter (uK w K) (m + K) = w m) := by
  have hP : Psi w M K = DictoStacking.Psi w M K := funext (Psi_eq w M K)
  simp only [hP, Psi_eq, pieceSet2_eq, pieceSet_eq]
  exact DictoStacking.window_copy w M K

/-- **Theorem 2 (a), two-sided words.** For every two-sided word and every choice of axes, the moved pieces cover space, their
open pieces do not overlap, and each is moved by a motion keeping squared distances. -/
theorem word_tiling2 (w : ℤ → Bool) (M : ℤ → P) :
    (∀ p : P, ∃ t ∈ fcc, shift ((G2 w M (idx t)).symm p) t ∈ H0 ∨ shift ((G2 w M (idx t)).symm p) t ∈ HI0) ∧
    (∀ (p : P) (t s : ℤ × ℤ × ℤ), t ∈ fcc → s ∈ fcc →
      (shift ((G2 w M (idx t)).symm p) t ∈ H0o → shift ((G2 w M (idx s)).symm p) s ∈ H0o → t = s) ∧
      (shift ((G2 w M (idx t)).symm p) t ∈ HI0o → shift ((G2 w M (idx s)).symm p) s ∈ HI0o → t = s) ∧
      ¬ (shift ((G2 w M (idx t)).symm p) t ∈ H0o ∧ shift ((G2 w M (idx s)).symm p) s ∈ HI0o)) ∧
    (∀ (m : ℤ) (p q : P), sq (G2 w M m p - G2 w M m q) = sq (p - q)) := by
  simp only [G2_eq]
  exact DictoStacking.word_tiling2 w M

/-- **Four bonds, two-sided words.** -/
theorem four_bonds2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) {x : P} (hx : x ∈ cores2 w M) :
    ∃ L : List P, L.length = 4 ∧ L.Nodup ∧ ∀ y, (y ∈ cores2 w M ∧ sq (y - x) = 3) ↔ y ∈ L := by
  rw [cores2_eq] at hx ⊢
  exact DictoStacking.four_bonds2 w M hM hx

/-- **Whole shared hexagons, two-sided words.** -/
theorem hexagons2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) {t t' : ℤ × ℤ × ℤ} (ht : t ∈ fcc) (ht' : t' ∈ fcc)
    (κ κ' : Bool) (hb : sq (ptw2 w M t' κ' 0 - ptw2 w M t κ 0) = 3) :
    (facingR (verts2 w M t κ) (ptw2 w M t κ 0) (ptw2 w M t' κ' 0)).length = 6 ∧
    (facingR (verts2 w M t κ) (ptw2 w M t κ 0) (ptw2 w M t' κ' 0)).Perm
      (facingR (verts2 w M t' κ') (ptw2 w M t' κ' 0) (ptw2 w M t κ 0)) := by
  simp only [ptw2_eq, verts2_eq] at hb ⊢
  exact DictoStacking.hexagons2 w M hM ht ht' κ κ' hb

/-- **Corners in pairs, two-sided words.** -/
theorem corners2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) (κ : Bool) {o : Z3}
    (ho : o ∈ offS κ) :
    ∃ t' ∈ fcc, ∃ κ' : Bool, (t', κ') ≠ (t, κ) ∧ (∃ o' ∈ offS κ', ptw2 w M t' κ' o' = ptw2 w M t κ o) ∧
      ∀ t'' ∈ fcc, ∀ κ'' : Bool, ∀ o'' ∈ offS κ'', ptw2 w M t'' κ'' o'' = ptw2 w M t κ o →
        (t'', κ'') = (t, κ) ∨ (t'', κ'') = (t', κ') := by
  simp only [ptw2_eq]
  exact DictoStacking.corners2 w M hM ht κ ho

/-- **The letters across a plane, two-sided words.** -/
theorem letters_across2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (m : ℤ) {x y a b : P}
    (hx : x ∈ cores2 w M) (hy : y ∈ cores2 w M) (hxy : sq (y - x) = 3) (hpl : f2 x < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 y)
    (ha : a ∈ cores2 w M) (hax : sq (a - x) = 3) (hay : a ≠ y)
    (hb : b ∈ cores2 w M) (hby : sq (b - y) = 3) (hbx : b ≠ x) :
    (w m = true → sq (a - b) = 25 / 3 ∨ sq (a - b) = 49 / 3) ∧
    (w m = false → sq (a - b) = 11 ∨ sq (a - b) = 19) := by
  rw [cores2_eq] at hx hy ha hb
  exact DictoStacking.letters_across2 w M hM m hx hy hxy hpl ha hax hay hb hby hbx

/-- **Bonds inside a layer are staggered, two-sided words.** -/
theorem letters_inside2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) {x y a b : P}
    (hx : x ∈ cores2 w M) (hy : y ∈ cores2 w M) (hxy : sq (y - x) = 3)
    (hin : ∀ m : ℤ, ¬ (f2 x < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 y) ∧ ¬ (f2 y < 4 * (m : ℝ) ∧ 4 * (m : ℝ) < f2 x))
    (ha : a ∈ cores2 w M) (hax : sq (a - x) = 3) (hay : a ≠ y)
    (hb : b ∈ cores2 w M) (hby : sq (b - y) = 3) (hbx : b ≠ x) :
    sq (a - b) = 11 ∨ sq (a - b) = 19 := by
  rw [cores2_eq] at hx hy ha hb
  exact DictoStacking.letters_inside2 w M hM hx hy hxy hin ha hax hay hb hby hbx

/-- **Proposition 3, h plane, two-sided words.** -/
theorem prop3_h2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (m : ℤ) (hm : w m = true)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet2 w M t true) (pieceSet2 w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m + 1 → touches (pieceSet2 w M t true) (pieceSet2 w M t' κ') →
        faceIn2 w M t true m = faceIn2 w M t' κ' m) ∧
    (idx t = m + 1 →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet2 w M t false) (pieceSet2 w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m → touches (pieceSet2 w M t false) (pieceSet2 w M t' κ') →
        faceIn2 w M t false m = faceIn2 w M t' κ' m) := by
  simp only [faceIn2_eq, pieceSet2_eq]
  exact DictoStacking.prop3_h2 w M hM m hm ht

/-- **Proposition 3, c plane, two-sided words.** -/
theorem prop3_c2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (m : ℤ) (hm : w m = false)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (idx t = m →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m + 1 ∧ touches (pieceSet2 w M t true) (pieceSet2 w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m + 1 → touches (pieceSet2 w M t true) (pieceSet2 w M t' κ') →
        faceIn2 w M t true m ⊆ faceIn2 w M t' κ' m) ∧
    (idx t = m + 1 →
      (∃ t' ∈ fcc, ∃ κ' : Bool, idx t' = m ∧ touches (pieceSet2 w M t false) (pieceSet2 w M t' κ')) ∧
      ∀ t' ∈ fcc, ∀ κ' : Bool, idx t' = m → touches (pieceSet2 w M t false) (pieceSet2 w M t' κ') →
        faceIn2 w M t false m ⊆ faceIn2 w M t' κ' m) := by
  simp only [faceIn2_eq, pieceSet2_eq]
  exact DictoStacking.prop3_c2 w M hM m hm ht

/-- **Proposition 4 (a), two-sided words.** Every piece has exactly ten neighbours in the contact network. -/
theorem ten_neighbours2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (x : Piece) :
    ((contactGraph2 w M).neighborSet x).ncard = 10 := by
  rw [contactGraph2_eq]; exact DictoStacking.ten_neighbours2 w M hM x

/-- **Proposition 4 (b), two-sided words.** -/
theorem prop4_b2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (x : Piece) :
    counts2 w M x ∈ ([(33, 18, 334), (34, 18, 332), (38, 16, 316), (38, 20, 302), (39, 16, 314), (43, 18, 286)] :
      List (ℕ × ℕ × ℕ)) := by
  rw [counts2_eq]; exact DictoStacking.prop4_b2 w M hM x

/-- **Proposition 4 (c), two-sided words: the four nearest planes decide.** -/
theorem prop4_c_local2 (w w' : ℤ → Bool) (M M' : ℤ → P) (hM : axesOK2 w M) (hM' : axesOK2 w' M') (x x' : Piece)
    (hk : x.1.2 = x'.1.2) (h0 : w (idx x.1.1 - 2) = w' (idx x'.1.1 - 2))
    (h1 : w (idx x.1.1 - 1) = w' (idx x'.1.1 - 1)) (h2 : w (idx x.1.1) = w' (idx x'.1.1))
    (h3 : w (idx x.1.1 + 1) = w' (idx x'.1.1 + 1)) : counts2 w M x = counts2 w' M' x' := by
  rw [counts2_eq, counts2_eq]; exact DictoStacking.prop4_c_local2 w w' M M' hM hM' x x' hk h0 h1 h2 h3

/-- **Proposition 4 (c), two-sided words.** An h among the piece's own two planes excludes the regular set. -/
theorem prop4_c_own_h2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (x : Piece)
    (h : w (idx x.1.1 - 1) = true ∨ w (idx x.1.1) = true) : counts2 w M x ≠ (33, 18, 334) := by
  rw [counts2_eq]; exact DictoStacking.prop4_c_own_h2 w M hM x h

/-- **Proposition 4 (c), two-sided words.** Own two planes c: the regular set or `(34, 18, 332)`, the latter exactly when the
next plane on the piece's side is h. -/
theorem prop4_c_own_c2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) (x : Piece)
    (h1 : w (idx x.1.1 - 1) = false) (h2 : w (idx x.1.1) = false) :
    (counts2 w M x = (33, 18, 334) ∨ counts2 w M x = (34, 18, 332)) ∧
    (counts2 w M x = (34, 18, 332) ↔
      (if x.1.2 then w (idx x.1.1 - 2) else w (idx x.1.1 + 1)) = true) := by
  rw [counts2_eq]; exact DictoStacking.prop4_c_own_c2 w M hM x h1 h2

/-- **Proposition 4 (c), two-sided words.** Both pieces at a lattice vector are regular exactly when the four nearest planes
are c. -/
theorem prop4_c_regular2 (w : ℤ → Bool) (M : ℤ → P) (hM : axesOK2 w M) {t : ℤ × ℤ × ℤ} (ht : t ∈ fcc) :
    (∀ κ : Bool, counts2 w M ⟨(t, κ), ht⟩ = (33, 18, 334)) ↔
      (w (idx t - 2) = false ∧ w (idx t - 1) = false ∧ w (idx t) = false ∧ w (idx t + 1) = false) := by
  simp only [counts2_eq]; exact DictoStacking.prop4_c_regular2 w M hM ht

/-! ## Theorem 5: three heptahedra of the triangular bipyramid

The integer model of the paper's proof (coordinates ×9 of the bipyramid of edge `2√2`, so edge `18√2`): the regular
tetrahedron with apex `bipN = (9, 9, 9)` and base corners `bipA 0 = (9, -9, -9)`, `bipA 1 = (-9, 9, -9)`,
`bipA 2 = (-9, -9, 9)`, glued on its base face to its mirror image, is the triangular bipyramid; its centre `bipO = (-3, -3, -3)`
is the centroid of the shared face (`bip_model`). `hepta k` is the heptahedron of the bipyramid on the face
`A_k A_(k+1) N`: the cone from `O` over the face (the convex combinations of `O, A_k, A_(k+1), N`), its three face corners cut
off a third of the way along the edges (a corner's weight at most `2/3`). `threeSolid` is the union of the three heptahedra
round the apex `N`, left in place; `solidH` the intersection of eleven half-spaces. -/

def bipN : P := (9, 9, 9)
def bipA : Fin 3 → P := ![(9, -9, -9), (-9, 9, -9), (-9, -9, 9)]
def bipO : P := (-3, -3, -3)

/-- The heptahedron on the face `A_k A_(k+1) N`. -/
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

/-- The fifteen corners. -/
def solidCorner : Fin 15 → P :=
  ![(-9, -3, 3), (-9, 3, -3), (-7, -7, 5), (-7, 5, -7), (-3, -9, 3), (-3, -3, 9), (-3, 3, -9), (-3, 9, -3), (3, -9, -3),
    (3, -3, -9), (3, 3, 9), (3, 9, 3), (5, -7, -7), (9, -3, -3), (9, 3, 3)]

/-- The two motions: the half turn about the `z`-axis, and the half turn about the axis `(1, -1, 0)`, each followed by a
translation. -/
def mot : Bool → P → P
  | false, p => (9 - p.1, 3 - p.2.1, p.2.2 - 3)
  | true, p => (-9 - p.2.1, -3 - p.1, 3 - p.2.2)

/-- The period lattice: 12 times the lattice of integer vectors with even coordinate sum, which is 6 times this entry's `fcc`. -/
def lat12 : Set (ℤ × ℤ × ℤ) := {t | 12 ∣ t.1 ∧ 12 ∣ t.2.1 ∧ 12 ∣ t.2.2 ∧ 24 ∣ t.1 + t.2.1 + t.2.2}

/-- An integer vector as a point. -/
def toP (t : ℤ × ℤ × ℤ) : P := ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ))

/-- The copy of the solid in orientation `k` at the vector `t`. -/
def tile (k : Bool) (t : ℤ × ℤ × ℤ) : Set P := (fun p => mot k p + toP t) '' threeSolid

/-- The corners as integer points. -/
def cornerZ : Fin 15 → ℤ × ℤ × ℤ :=
  ![(-9, -3, 3), (-9, 3, -3), (-7, -7, 5), (-7, 5, -7), (-3, -9, 3), (-3, -3, 9), (-3, 3, -9), (-3, 9, -3), (3, -9, -3),
    (3, -3, -9), (3, 3, 9), (3, 9, 3), (5, -7, -7), (9, -3, -3), (9, 3, 3)]

/-- The eleven faces `⟪n, p⟫ ≤ b`, in the order of `solidH`. -/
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

/-- **The model.** The four corners of the tetrahedron are at squared distance 648 (edge `18√2`): it is regular; `bipO` is the
centroid of its base face. -/
theorem bip_model : sq (bipN - bipA 0) = 648 ∧ sq (bipN - bipA 1) = 648 ∧ sq (bipN - bipA 2) = 648 ∧
    sq (bipA 0 - bipA 1) = 648 ∧ sq (bipA 1 - bipA 2) = 648 ∧ sq (bipA 2 - bipA 0) = 648 ∧
    (1 / 3 : ℝ) • (bipA 0 + bipA 1 + bipA 2) = bipO := by
  simp only [sq, bipN, bipA, bipO, Fin.isValue, Matrix.cons_val, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.smul_mk,
    smul_eq_mul, Prod.mk.injEq]
  norm_num

/-- **Theorem 5 (a): the union of the three heptahedra is the intersection of eleven half-spaces.** -/
theorem three_solid_eq : threeSolid = solidH := by
  exact DictoStacking.three_solid_eq

/-- **Theorem 5 (a): the solid is convex.** -/
theorem three_solid_convex : Convex ℝ threeSolid := by
  exact DictoStacking.three_solid_convex

/-- **Theorem 5 (a): the three heptahedra have pairwise disjoint interiors.** -/
theorem hepta_disjoint : Pairwise fun i j : Fin 3 => Disjoint (interior (hepta i)) (interior (hepta j)) := by
  exact DictoStacking.hepta_disjoint

/-- **Theorem 5 (a): the solid is the convex hull of its fifteen corners.** -/
theorem three_solid_hull : threeSolid = convexHull ℝ (Set.range solidCorner) := by
  exact DictoStacking.three_solid_hull

/-- **Theorem 5 (a): 15 corners.** The fifteen corners are exactly the extreme points of the solid. -/
theorem three_solid_extreme : Set.extremePoints ℝ threeSolid = Set.range solidCorner := by
  exact DictoStacking.three_solid_extreme

/-- The corners as integer points; they are distinct. -/
theorem corners_int : (∀ j, solidCorner j = toP (cornerZ j)) ∧ Function.Injective cornerZ := by
  exact ⟨DictoStacking.solidCorner_eq, DictoStacking.cornerZ_injective⟩

/-- The eleven half-spaces of `solidH` are those of `faceN`, `faceB`. -/
theorem solidH_faces :
    solidH = {p | ∀ i, ((faceN i).1 : ℝ) * p.1 + (faceN i).2.1 * p.2.1 + (faceN i).2.2 * p.2.2 ≤ faceB i} := by
  exact DictoStacking.solidH_faces

/-- Every corner satisfies every face inequality. -/
theorem faces_valid : ∀ i j, dotZ (faceN i) (cornerZ j) ≤ faceB i := by
  exact DictoStacking.faces_valid

/-- **Theorem 5 (a): 11 faces.** The numbers of corners on the faces: the base face has nine, the cut at the apex three, the
three side faces six each, the six cuts at the base corners three each. -/
theorem face_sizes : (List.ofFn fun i => (faceCorners i).card) = [9, 3, 6, 6, 6, 3, 3, 3, 3, 3, 3] := by
  exact DictoStacking.face_sizes

/-- The triangle at the apex is equilateral. -/
theorem face_equilateral : ∀ u ∈ faceCorners 1, ∀ v ∈ faceCorners 1, ∀ u' ∈ faceCorners 1, ∀ v' ∈ faceCorners 1,
    u ≠ v → u' ≠ v' → sqdZ (cornerZ u) (cornerZ v) = sqdZ (cornerZ u') (cornerZ v') := by
  exact DictoStacking.face_equilateral

/-- The six triangles at the base corners are right triangles. -/
theorem face_right : ∀ i : Fin 11, 5 ≤ i.1 → ∃ u ∈ faceCorners i, ∃ v ∈ faceCorners i, ∃ w ∈ faceCorners i,
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      sqdZ (cornerZ u) (cornerZ v) + sqdZ (cornerZ v) (cornerZ w) = sqdZ (cornerZ u) (cornerZ w) := by
  exact DictoStacking.face_right

/-- The three side faces are regular hexagons: their six corners lie at squared distance 72 from the centre (coordinates ×6),
and each has exactly two corners of the face at squared distance 72 (the sides equal the radius). -/
theorem face_hexagon : ∀ i : Fin 11, 2 ≤ i.1 → i.1 ≤ 4 →
    ∀ u ∈ faceCorners i,
      sqdZ (6 * (cornerZ u).1, 6 * (cornerZ u).2.1, 6 * (cornerZ u).2.2)
        (∑ j ∈ faceCorners i, (cornerZ j).1, ∑ j ∈ faceCorners i, (cornerZ j).2.1, ∑ j ∈ faceCorners i, (cornerZ j).2.2)
        = 36 * 72 ∧
      ((faceCorners i).filter fun v => sqdZ (cornerZ u) (cornerZ v) = 72).card = 2 := by
  exact DictoStacking.face_hexagon

/-- **Theorem 5 (a): 24 edges.** -/
theorem edge_count : edgeSet.card = 24 := by
  exact DictoStacking.edge_count

/-- **Theorem 5 (b).** The copies `tile k t` (two orientations `k`, `t` in the period lattice) cover space, two copies with
distinct indices have disjoint interiors, and each is moved by a motion keeping squared distances. -/
theorem three_tiling :
    (∀ p : P, ∃ t ∈ lat12, ∃ k : Bool, p ∈ tile k t) ∧
    (∀ (k k' : Bool) (t t' : ℤ × ℤ × ℤ), t ∈ lat12 → t' ∈ lat12 → (k, t) ≠ (k', t') →
      Disjoint (interior (tile k t)) (interior (tile k' t'))) ∧
    (∀ (k : Bool) (p q : P), sq (mot k p - mot k q) = sq (p - q)) := by
  exact DictoStacking.three_tiling

/-- **Theorem 5 (b): two orientations.** The two copies of a period are not translates of each other. -/
theorem two_orientations : ¬ ∃ v : P, tile true (0, 0, 0) = (· + v) '' tile false (0, 0, 0) := by
  exact DictoStacking.two_orientations

/-- **Theorem 5 (a): the volume.** In the integer model (edge `18√2`) the solid has volume `1728`. -/
theorem three_solid_volume : MeasureTheory.volume threeSolid = 1728 := by
  exact DictoStacking.three_solid_volume

open scoped Pointwise in
/-- **Theorem 5 (a): volume `2√2/27`.** Scaled by `1/(18√2)`, so that the bipyramid has edge 1, the solid has volume
`2√2/27`. -/
theorem three_solid_volume_unit :
    MeasureTheory.volume ((1 / (18 * √2) : ℝ) • threeSolid) = ENNReal.ofReal (2 * √2 / 27) := by
  exact DictoStacking.three_solid_volume_unit

/-- **Control.** A copy shifted by one unit overlaps a copy of the tiling in interior points. -/
theorem shift_control : ¬ Disjoint (interior (tile false (1, 0, 0))) (interior (tile true (24, 0, 0))) := by
  exact DictoStacking.shift_control


end HeptaStacking
