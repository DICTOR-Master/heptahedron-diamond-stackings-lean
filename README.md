# The regular heptahedron in every diamond stacking, in Lean

A Lean 4 / Mathlib formalisation of **Propositions 1, 3, 4 and Theorems 2 and 5 of DICTO's paper #127**, *One Piece in Every Diamond Stacking*
(Version 1, 4 December 2026, DICTO DOI: [10.5281/zenodo.24816786](https://doi.org/10.5281/zenodo.24816786)): the heptahedron cut from the regular tetrahedron builds every stacking of diamond, cubic and hexagonal layers in any
order, with every bond a whole shared hexagon; and in every stacking the walk counts of the pieces' contact network depend on the
letters of the planes near each piece, which on the bond network of diamond itself they do not. Words may be one-sided or two-sided (one letter for every
plane, e.g. the bi-infinite Fibonacci word). And three heptahedra of the triangular bipyramid make one convex solid with
11 faces that fills space by itself (Theorem 5).

**Known, new, and the question answered.** The piece is known: it is half of a rhombohedron cut by a plane through its centre,
a type of space-filling heptahedron in Goldberg's list (1978, type 7-XVII; Goldberg 1977 for the halves of rhombohedra), noted
by Conway and Torquato (2006) as a truncated tetrahedron with a small tetrahedron glued to it; its tiling is the quarter-cubic
honeycomb with each small tetrahedron glued to one truncated tetrahedron, and Gabbrielli, Jiao and Torquato (2012) observed the
four sets of planes along which the layers of that honeycomb can slide. New in the source and proved here: the pieces stay
whole across three of the four sets of planes (Proposition 1); turning everything above a plane by 60° about a diamond bond
gives, for every word in c and h, a tiling by this one piece whose cores are the diamond-type network of that stacking, with
every bond a whole shared hexagon (Theorem 2); the letter of a plane shows where the cut triangles meet (Proposition 3); and in
every stacking each piece touches exactly ten pieces, its counts at distance 2 and its closed walks of lengths 3 and 4 take
only six sets of values, and the letters of the four planes nearest the piece decide which (Proposition 4); and the three
heptahedra of the triangular bipyramid round one apex (pieces of the kind of DICTO's #126, cut from the bipyramid's centre) form
a convex solid with 11 faces, 15 corners and 24 edges that tiles space with two copies in each period (Theorem 5). Question answered
(DICTO's): does one heptahedron make a proper stacking of diamond, and for which stackings? For every stacking.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

The piece `H0` is the regular tetrahedron `O, X₁, X₂, X₃` with its three corners `Xᵢ` cut off a third of the way along the
edges (half of a rhombohedron, Goldberg's type 7-XVII; the heptahedron of Conway and Torquato). With its point reflection it
tiles space by the lattice `fcc`; the cores sit on the diamond network.

* **Free planes** (`free_planes`, `free_planes_f3`, `free_planes_f4`, `no_free_plane_f1`). No piece crosses a plane
  `x - y - z = 4m` (nor the planes of two other directions); every plane across `(1,1,1)` cuts a piece.
* **The turn** (`rot_axis`, `f2_rot`, `sq_rot`, `rot_six`, `rot_three_ne`). `rot` is the 60° turn about `(1, -1, -1)`, a
  rational matrix.
* **Every word tiles** (`word_tiling`, Theorem 2 (a)). For every word `w` in c and h, turning everything above each h plane by
  60° gives a tiling by exact copies of the piece.
* **Every word is a diamond stacking** (Theorem 2 (b), (c)), when the axes are diamond bonds crossing their planes (`axesOK`):
  every core has exactly four bonded cores (`four_bonds`); across every bond the six facing core vertices of the two ends
  coincide (`hexagons`); every corner of a small tetrahedron is a corner of exactly one other (`corners`); at a bond across a
  plane the other neighbours of its ends are at squared distances `25/3` or `49/3` (eclipsed) when the plane is h and `11` or
  `19` (staggered) when it is c (`letters_across`); bonds inside a layer are staggered (`letters_inside`).
* **Ten contacts in every stacking** (`ten_contacts`, Proposition 4 (a)). Two pieces touch when they have three common points
  not on a line (their intersection is convex: a common region of positive area). In every stacking every piece touches exactly
  ten pieces: seven in its own layer, and two and one (or one and two) across its two planes, whatever their letters.
* **The faces in a layer plane** (`prop3_h`, `prop3_c`, Proposition 3). `faceIn` is the set of points of a piece in a plane
  `x - y - z = 4m`. An `HI0` piece has a triangle in its top plane and an `H0` piece in its bottom plane. At an h plane that
  face is exactly the face there of the piece touching it across the plane (the triangles meet whole); at a c plane it lies
  inside that face (the triangle lies on the pentagon); in both cases such a piece exists. Areas (`prop3_shares_lo`,
  `prop3_shares_up`, `prop3_seven`): `planeArea m S` is the area of `S` in the plane `x - y - z = 4m` measured in the
  coordinates `(y, z)` of the plane (the true area is `√3` times it, so shares are unchanged). The pentagon face of an `H0`
  piece in its top plane, and of an `HI0` piece in its bottom plane, meets the faces there of the pieces touching it across
  the plane in the shares `1/7` and `6/7` of its area, both occurring and no other; and it has seven times the area of the
  triangle face of the other piece of the same core lattice vector in that plane.
* **The contact network hears the four nearest planes** (Proposition 4 (b), (c)). In the contact network (`contactGraph`, a
  `SimpleGraph` on the pieces) every piece has ten neighbours (`ten_neighbours`). The number of pieces at network distance 2 and
  the numbers of closed walks of lengths 3 and 4 at a piece (`counts`) are one of `(33, 18, 334)` (the regular tiling's),
  `(34, 18, 332)`, `(38, 16, 316)`, `(38, 20, 302)`, `(39, 16, 314)`, `(43, 18, 286)` (`prop4_b`). They are decided by the
  kind of the piece and the letters of its own two planes and the next plane on each side (`prop4_c_local`, any two stackings);
  an h among its own two planes excludes the regular set (`prop4_c_own_h`); with both own planes c the set is the regular one
  or `(34, 18, 332)`, the latter exactly when the next plane on the piece's side is h (`prop4_c_own_c`); both pieces at a
  lattice vector are regular exactly when the four planes are c (`prop4_c_regular`).
* **Two-sided words** (`G2`, `two_sided_rule`, `two_sided_extends`, `window_copy` and the theorems ending in `2`). A
  two-sided word `w : ℤ → Bool` has a letter for every plane `x - y - z = 4m`, `m ∈ ℤ`. The layer between `s = 0` and `s = 4`
  stays; at every h plane the layers above are turned by 60° and the layers below are turned back (`two_sided_rule`: across
  every plane the motion changes by the turn exactly at h). A two-sided word c at every plane `m ≤ 0` gives the one-sided
  motions (`two_sided_extends`). The window lemma (`window_copy`): for every `K`, everything above the plane `s = -4K` is one
  rigid copy (`Psi`, lowering `s` by `4K`) of the part above `s = 0` of the tiling of a one-sided word (`uK w K`, the letters
  read from plane `-K` on), piece by piece and letter by letter, with crossing-bond axes. Each statement of Theorem 2,
  Proposition 3 and Proposition 4 speaks of a few layers around one place, so it holds for every two-sided word:
  `word_tiling2`, `four_bonds2`, `hexagons2`, `corners2`, `letters_across2`, `letters_inside2`, `prop3_h2`, `prop3_c2`,
  `ten_neighbours2`, `prop4_b2`, `prop4_c_local2`, `prop4_c_own_h2`, `prop4_c_own_c2`, `prop4_c_regular2`.
* **Three heptahedra, one convex solid that fills space** (Theorem 5). In the integer model of the paper's proof (the
  bipyramid's tetrahedron with apex `N = (9, 9, 9)` and base corners `A₀ = (9, -9, -9)`, `A₁ = (-9, 9, -9)`, `A₂ = (-9, -9, 9)`,
  edge `18√2`, centre `O = (-3, -3, -3)`; `bip_model`), `hepta k` is the cone from `O` over the face `A_k A_(k+1) N` with its
  three face corners cut a third of the way along the edges, and `threeSolid` the union of the three, left in place. (a) It is
  the intersection of eleven half-spaces (`three_solid_eq`), convex (`three_solid_convex`), the three heptahedra have pairwise
  disjoint interiors (`hepta_disjoint`); it is the convex hull of fifteen corners (`three_solid_hull`), which are exactly its
  extreme points (`three_solid_extreme`, `corners_int`); its eleven faces (`solidH_faces`, `faces_valid`, `face_sizes`) are a
  nine-sided face, an equilateral triangle (`face_equilateral`), three regular hexagons (`face_hexagon`) and six right
  triangles (`face_right`), and it has 24 edges (`edge_count`, pairs of corners on two common faces); its volume is `1728` in
  the model and `2√2/27` at edge 1 (`three_solid_volume`, `three_solid_volume_unit`; `1728 = 2√2/27 × (18√2)³`). (b) Its copies
  `tile k t`, in two orientations `k` (half turns about the `z`-axis and about `(1, -1, 0)`, then a translation) at the vectors
  `t` of 12 times the fcc lattice of integer vectors with even coordinate sum (6 times this entry's `fcc`, the paper's 6 times; determinant 3456 = 2 × 1728), cover space and have pairwise disjoint interiors (`three_tiling`); the two copies of a period
  are not translates of each other (`two_orientations`). Control: a copy shifted by one unit overlaps a copy of the tiling
  (`shift_control`).
* **The offset tables** (`piece_offsets`). Points of a piece are given by integer offsets from its core centre (coordinates
  ×6); the 12 core vertices are the points at one and two thirds of the tetrahedron's edges, the small tetrahedron's corners
  are `O` and the `Xᵢ/3`, and each lies in the piece.

## Correspondence with the paper

| #127 | Lean (`Challenge.lean`) |
|---|---|
| Proposition 1 | `free_planes`, `free_planes_f3`, `free_planes_f4`, `no_free_plane_f1` |
| Theorem 2 (a) | `word_tiling` (with `rot_axis`, `f2_rot`, `sq_rot`, `rot_six`, `rot_three_ne`) |
| Theorem 2 (b) | `four_bonds`, `hexagons`, `letters_across`, `letters_inside` |
| Theorem 2 (c) | `corners` |
| Proposition 3 | `prop3_h`, `prop3_c` (set statements), `prop3_shares_lo`, `prop3_shares_up`, `prop3_seven` (areas) |
| Proposition 4 (a) | `ten_contacts`, `ten_neighbours` |
| Proposition 4 (b) | `prop4_b` |
| Proposition 4 (c) | `prop4_c_local`, `prop4_c_own_h`, `prop4_c_own_c`, `prop4_c_regular` |
| Two-sided words (the construction) | `two_sided_rule`, `two_sided_extends`, `window_copy` |
| Theorem 2, two-sided words | `word_tiling2`, `four_bonds2`, `hexagons2`, `corners2`, `letters_across2`, `letters_inside2` |
| Proposition 3, two-sided words | `prop3_h2`, `prop3_c2` |
| Proposition 4, two-sided words | `ten_neighbours2`, `prop4_b2`, `prop4_c_local2`, `prop4_c_own_h2`, `prop4_c_own_c2`, `prop4_c_regular2` |
| Theorem 5, the model (proof of (b)) | `bip_model` |
| Theorem 5 (a): convex union, disjoint interiors | `three_solid_eq`, `three_solid_convex`, `hepta_disjoint` |
| Theorem 5 (a): 11 faces, 15 corners, 24 edges | `three_solid_hull`, `three_solid_extreme`, `corners_int`, `solidH_faces`, `faces_valid`, `face_sizes`, `face_equilateral`, `face_right`, `face_hexagon`, `edge_count` |
| Theorem 5 (a): volume `2√2/27` (1728 in the model) | `three_solid_volume`, `three_solid_volume_unit` |
| Theorem 5 (b) | `three_tiling`, `two_orientations` |
| Theorem 5, the shifted copy (the paper's control) | `shift_control` |

**Scope.** Every statement above holds for every one-sided word (`w : ℕ → Bool`, the planes `m ≤ 0` c; finite words
included) and, in the theorems ending in `2`, for every two-sided word (`w : ℤ → Bool`). Theorem 2 (a) holds for any choice of
axes; Theorem 2 (b), (c), Proposition 3 and Proposition 4 assume, as the paper's construction does, that each axis is a diamond
bond crossing its plane (`axesOK`, `axesOK2`).

**Not formalised** (the paper's other content):

* the area statements of Proposition 3 for two-sided words (the entry proves them for the words of the paper's construction,
  one letter for each plane above the first; the set statements are proved for both);
* in Proposition 3, which face takes which share (in a c plane the triangle 1/7 and a pentagon 6/7, in an h plane two pentagons) and that exactly one piece takes each share: the entry proves that both shares occur and no other;
* that the face of a piece in a layer plane is a pentagon or a triangle (the statements are about the sets faceIn; their areas are in the ratio 7 to 1);
* the number sequences of Section 6 beyond Proposition 4 (pieces at distance n and closed walks of length n for n up to 14): of
  their terms only those at distance 1 and 2 and walk lengths 3 and 4 are proved here, for every stacking, through
  `ten_neighbours`, `prop4_b` and, for the regular tiling, `prop4_c_regular` (33, 18, 334);
* in the proof of Theorem 5 (a), the dihedral angles (their cosines are stated in the proof, not in the theorem), and the
  reading of the faces and edges as the
  faces and edges of a polytope: the entry proves the eleven half-spaces and the corners on each plane as integer data, and
  counts as edges the pairs of corners on two common faces;
* the paper's search for Theorem 5 (the numerical search of 36,675 placements; the exact SAT search on a torus), which the
  explicit tiling and its Lean proof replace;
* the paper's checks by computer (all words of 8 letters and long words; the periodic stackings counted from a neighbour rule),
  which the Lean proofs replace for the statements above.

## Why it is of interest

* **One shape, every stacking.** Diamond, lonsdaleite and their polytypes differ only in the order of cubic (c) and hexagonal
  (h) layers, the stacking notation of Jagodzinski (1949). Theorem 2 gives a single convex polyhedron that tiles space in one
  way for each word in c and h, uncountably many, periodic or not (the Fibonacci stacking among them), with the cores forming
  exactly the diamond-type network of that word and every bond a whole shared hexagon. Sliding layers (Gabbrielli, Jiao and
  Torquato 2012) keeps the pieces' directions and in general breaks the hexagon bonds; the 60° turn keeps every bond, and the
  letters are proved to be eclipsed exactly at the h planes.
* **The pieces hear the stacking; diamond's atoms do not.** On the bond network of diamond and of every close-packed stacking,
  the closed walks and the closed non-backtracking loops at an atom are the same in every stacking, at every length, and the
  polygons through an atom are the same up to length 17; the first difference is at polygon length 18 (DICTO's paper #102,
  Theorem 1 and Theorem 5; machine-checked in DICTO's Palomar entry PALOMAR-2026-11-28-000087). Proposition 4 shows that the
  contact network of the pieces is different: already at network distance 2 and at closed walks of length 4 it takes six sets
  of values, decided by the letters of exactly the four planes nearest the piece, in every stacking. So local stacking order,
  invisible to the walk statistics of the atoms, shows in how the space-filling pieces touch: an h among a piece's own two
  planes always changes its counts (`prop4_c_own_h`).
* **Audience.** Tilings of space by one polyhedron and space-filling polyhedra (Goldberg; Conway and Torquato; Gabbrielli,
  Jiao and Torquato), the combinatorics of polytypes and stacking sequences, and walk and loop statistics of crystal networks
  (Nagle 1966 and Thorpe 1972 for walks on stackings; #102 for loops). The proofs also give a reusable pattern for statements
  about every stacking at once: a rigid window lemma (`window_copy`) reduces a statement about a bi-infinite word to one-sided
  words read from a lower plane.

## Literature and sources checked

Sources checked (as listed in the paper's Section 8): Goldberg 1977 (halves of rhombohedra, Section 4) and 1978 (the type
7-XVII, "1/2 of rhombohedron", and the half parallelepipeds 7-XVI; no layers, turns or stackings); Conway and Torquato 2006 (the
piece and its tiling); Gabbrielli, Jiao and Torquato 2012 (the honeycomb, its four sets of planes and sliding layers; non-periodic
tilings by sliding; no turning of layers, no diamond polytypes, no glued heptahedron); standard references on the quarter-cubic
honeycomb (built of slab layers); DICTO's papers #126 (the regular tiling, Theorem 1 there) and #102 (the Loop Equality). A web
search for tilings by this heptahedron in the stackings of diamond (diamond, lonsdaleite, polytypes) found none, and we know
of no earlier formalisation of these statements. For Theorem 5 (sources as listed in the paper's Section 8): Goldberg's papers on space-filling
polyhedra of 6 to 16 faces (1976–1982; no 11-faced space-filler), Grünbaum and Shephard (1980; no 11-faced tile), Inchbald's
four space-filling hendecahedra (none with a nine-sided face), Wikipedia "Hendecahedron", and web searches; none contains this
solid. We claim no more than this: as far as these sources show,
Theorem 2, Proposition 3, Proposition 4 and Theorem 5 are new; Proposition 1 refines the observation of Gabbrielli, Jiao and Torquato from
the separate tiles to the glued pieces.

## Proof account

The library `DictoStacking` holds the proofs. `Stacking`: the slabs and Theorem 2 (a) (a motion of each slab that keeps `s`
gives a tiling). `Bonds`, `Hexagons`: in coordinates ×6 every core is an integer point, and the bonds, shared hexagons and
paired corners are checked at one cubic and one hexagonal plane as Presburger arithmetic (`omega`, `decide`). `Reduction`: any
crossing bond as axis gives the same turned tiling; a lattice translation carries each plane to the next. `Compose`: around
every plane of every word the two layers are an exact rigid copy of the cubic or the hexagonal reference window (`composition`),
so the local checks hold everywhere; a core's bonds and shared corners lie in the two layers of the plane it is nearest to.
The neighbour across the other plane of a layer is reached because the motions are affine and a turn about a line along
`(1, -1, -1)` does not change displacements along it (`gw_diff`, `dl_axis`). Contacts: `ContactGeom` (the definition, the
certificate that points on two planes are on a line, frames keep contacts), `ContactRef` (generated: for each of twelve classes of
reference core, every core whose piece can reach it, with a certificate re-checked by Lean: three common points not on a line, or
two planes holding the whole intersection), `ContactRule` (the pieces of every word are frame images of reference pieces),
`ContactTen` (the count). Counts: `ContactWalk` (the displacement part of each layer's motion is linear, keeps lengths and
turns by 60° exactly across an h plane; the ten contacts as integer rule vectors), `ContactBall` (an integer model of the
contacts within two steps of a piece, in one frame, with the letters of the four nearest planes; every listed contact is a piece;
`transfer`: the contacts of a piece at a model point are the pieces at its model neighbours), `ContactCount` (the walk counts of
a locally finite graph, `W(n+1)(u, v)` as a sum over the neighbours of `u`, closed walks of length 4 from the neighbour lists of
the piece and of its neighbours; the model's counts for the 16 letter patterns and 2 kinds evaluated by `decide +kernel`).
Faces: `FaceShare` (generated: the faces of the reference pieces in the two reference planes, as half-planes in the plane, with
certified vertex cycles, shoelace shares and Farkas certificates for the set claims), `FaceWord` (the face of every piece of
every word in each of its planes is the image of a reference face under a frame and a translation inside the plane, the same map
for the pieces touching it across the plane), `AreaPoly` (the area of a triangle of `ℝ × ℝ` is `|det| / 2`, the standard
triangle and its mirror image filling the unit square; a polygon covered by triangles with corners in it, any two separated by
a line, has the sum of their areas), `FaceArea` (generated: each pentagon face, its two parts across the plane and the
triangle face, triangulated from a corner, with separating lines and a decision tree giving each point its triangle and
barycentric weights; areas 126, 18 and 108 in coordinates ×6), `Prop3Area` (the layer maps are affine, so in the coordinates
`(y, z)` the map from a reference window to the plane multiplies every area by one positive finite constant; the shares and the
ratio seven are those of the reference faces). Two-sided words: `TwoSided` (the motions `G2`, Theorem 2 (a) from the general
slab theorem; the window lemma `window`: for `m ≥ 1 - K` the motion of slab `m` is `Psi` after the motion of slab `m + K` of the
one-sided word `uK w K`, by induction over the slabs with the same rule at every plane; then each one-sided theorem is read in the
window `K = Kof j ≥ 5 - j` around the layer `j` it speaks of: the pieces, bonds, faces and contacts it involves lie within two
layers, so inside the window, and `Psi` keeps squared distances, contacts and images of sets).
Theorem 5: `ThreeDefs` (the bipyramid, the heptahedra, the eleven half-spaces, the motions and the lattice; tools: a point
inside a closed half-space with a nonzero normal is in the open half-space, convex combinations of four points, a supporting
inequality tight inside a segment is tight at both ends), `ThreeGen` (generated by an exact rational computation, every step
re-checked by Lean: a decision tree of 14 leaves over face planes of the copies showing that every point of the fundamental
parallelepiped `0 ≤ y ≤ 12, 0 ≤ z ≤ 12, 0 ≤ x - y - z ≤ 24` lies in a named copy; a decision tree of 15 leaves over the faces of
a triangulation into 14 tetrahedra giving barycentric weights, so the solid lies in the hull of its corners; three independent
tight face inequalities at each corner, so each is extreme), `ThreeSolid` (the union of the heptahedra equals the half-spaces:
a point of the solid lies in the heptahedron of the sector where its coordinate opposite a base corner is least, with explicit
weights; the cover of space by the floor of the lattice coordinates and the parallelepiped; disjoint interiors: a point inside
two copies bounds the lattice difference, and each of the remaining cases is refuted by `linarith`; the face data by `decide`),
`VolTet` (a tetrahedron of `ℝ × ℝ × ℝ` has volume `|det| / 6`, the image of the standard tetrahedron of volume `1/6`, whose
volume comes from the ball of the sum norm by three halvings; these proofs are copied from DICTO's geometry library; a plane
has volume zero; scaling by `r` multiplies volume by `|r|³`), `ThreeVol` (generated: the solid is the union of the 14
tetrahedra of the triangulation, each leaf of the decision tree naming its tetrahedron; for each pair of tetrahedra an integer
plane with the two on its two sides, so they overlap in a null set; the determinants sum to `10368 = 6 · 1728`).
`Solution.lean` transfers each theorem by definitional unfolding and, for the graph, `contactGraph_eq`.

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 64 compared theorems; read this
  first.
- `Solution.lean`: the same definitions and statements with proofs, each transferred from the library by definitional
  unfolding (for the contact network, `contactGraph_eq`).
- `DictoStacking/`: the proof library (Stacking, Bonds, Hexagons, Reduction, Compose, ContactGeom, ContactRef, ContactRule,
  ContactTen, ContactWalk, ContactBall, ContactCount, FaceShare, FaceWord, TwoSided, ThreeDefs, ThreeGen, ThreeSolid, VolTet, ThreeVol, AreaPoly, FaceArea,
  Prop3Area). `ContactRef`, `FaceShare`, `ThreeGen`, `ThreeVol` and `FaceArea` are generated tables with certificates; Lean re-checks every certificate.
- `comparator.json`: the 64 compared theorems and the permitted axioms.
- `CLAIMS.md`: the claims formalised here and the theorems that prove each; what is not formalised is listed at its end.
- `formalization.yaml`: metadata (v0.4).

## Build and check

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. `scripts/verify-comparator.sh` runs the toolchain's
`lake comparator` with Lean's kernel and the independent kernels NanoDa and con-ron. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`; the finite checks are kernel evaluations (`decide`,
`decide +kernel`).

Controls. Changed Challenge statements are rejected by the comparator: five bonds instead of four, a wrong value in the six
sets of Proposition 4 (b), at a c plane the face across the plane claimed inside the triangle, h and c swapped across a plane
(two-sided words), slab 0 instead of slab 1 claimed fixed, and for Theorem 5 25 edges instead of 24, the corners cut at a
quarter instead of a third, the two copies of a period claimed translates of each other, the volume 1729 instead of 1728, and for Proposition 3 the share 2/7 instead of 1/7. In Lean, `shift_control` proves
that the model with one copy shifted by one unit overlaps. Changed library statements fail to compile: the letters
swapped, five bonds, the hexagonal window for every plane, an unpaired corner, a hexagon of four vertices, inside-layer bonds
eclipsed, and axes that are not crossing bonds; for Proposition 3, the c triangle claimed equal to the pentagon, a wrong
partner, the h pentagon claimed whole, the partners read with the bottom rule and the wrong plane; for two-sided words, the
layers below not turned back (turned forward), the letter below read one plane off, the window's letters shifted by one, a
window too small, the far plane's side swapped in Proposition 4 (c), and whole triangles claimed at a c plane; for the volume,
a wrong determinant total and a separating plane moved by one; for the areas of Proposition 3, the share 2/7, a pentagon
of area 127 and a wrong triangulation total.

Resources. Measured on a fresh clone: clean build plus the comparator with all three kernels take about 15 minutes on 16 cores, peak 21.7 GB, within the Palomar runner (16 cores, 32 GB). The independent kernel con-ron needs about 18.9 GB for this entry whatever the number of workers, so it cannot run on a 16 GB machine such as the free GitHub runner; there the comparator job is expected to fail for memory, not for a mismatch.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Authorship

DICTO proposed a proper stacking of heptahedra and diamond, the building by turns, the conjecture of
Proposition 4 and testing what the three-heptahedra solid builds (Theorem 5), and directed the work. Proofs, computations, the Lean statements and proofs, and drafting were done with Claude
(Anthropic); see `formalization.yaml`, section `automation`. The paper #127 has not been peer reviewed; no
independent human line-by-line audit of the Lean code has been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0.
