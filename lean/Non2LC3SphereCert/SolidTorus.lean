/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.PachnerPL3Sphere

namespace Non2LC3SphereCert

/-- Explicit 12-vertex, 27-tetrahedron simplicial solid torus `C_3 × D` (`D = c * C_3`):
core vertices are `0, 1, 2` (`v_i = (i, c)`), and the 9 boundary vertices are `3..11`
(`(i, a_m) ↦ 3 + 3*i + m`). Each slice `i → (i+1) mod 3` uses the staircase triangulation
for the disk vertex order `a_i < c < a_j < a_k`. -/
def solidTorusTets : List Tet :=
  [
    ⟨0, 1, 3, 7⟩, ⟨0, 1, 3, 8⟩, ⟨0, 1, 7, 8⟩, ⟨0, 2, 3, 4⟩, ⟨0, 2, 3, 11⟩,
    ⟨0, 2, 4, 11⟩, ⟨0, 3, 4, 7⟩, ⟨0, 3, 5, 8⟩, ⟨0, 3, 5, 11⟩, ⟨0, 4, 5, 8⟩,
    ⟨0, 4, 5, 11⟩, ⟨0, 4, 7, 8⟩, ⟨1, 2, 7, 9⟩, ⟨1, 2, 7, 11⟩, ⟨1, 2, 9, 11⟩,
    ⟨1, 3, 6, 7⟩, ⟨1, 3, 6, 8⟩, ⟨1, 6, 7, 9⟩, ⟨1, 6, 8, 9⟩, ⟨1, 7, 8, 11⟩,
    ⟨1, 8, 9, 11⟩, ⟨2, 3, 4, 9⟩, ⟨2, 3, 9, 11⟩, ⟨2, 4, 9, 10⟩, ⟨2, 4, 10, 11⟩,
    ⟨2, 7, 9, 10⟩, ⟨2, 7, 10, 11⟩
  ]

def insertTriUnique (tr : Nat × Nat × Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [tr]
  | q :: qs =>
    if tr == q then q :: qs
    else if triLt tr q then tr :: q :: qs
    else q :: insertTriUnique tr qs

def countTriInTets (tr : Nat × Nat × Nat) : List Tet → Nat
  | [] => 0
  | t :: rest => (if t.hasTri tr.1 tr.2.1 tr.2.2 then 1 else 0) + countTriInTets tr rest

def allEdgesOfTets (tets : List Tet) : List (Nat × Nat) :=
  tets.foldl (fun acc t =>
    insertEdgeUnique (t.v2, t.v3)
      (insertEdgeUnique (t.v1, t.v3)
        (insertEdgeUnique (t.v1, t.v2)
          (insertEdgeUnique (t.v0, t.v3)
            (insertEdgeUnique (t.v0, t.v2)
              (insertEdgeUnique (t.v0, t.v1) acc)))))) []

def allTrisOfTets (tets : List Tet) : List (Nat × Nat × Nat) :=
  tets.foldl (fun acc t =>
    insertTriUnique (t.v1, t.v2, t.v3)
      (insertTriUnique (t.v0, t.v2, t.v3)
        (insertTriUnique (t.v0, t.v1, t.v3)
          (insertTriUnique (t.v0, t.v1, t.v2) acc)))) []

/-- Verify every combinatorial property of the 12-vertex, 27-tetrahedron solid torus:
- 12 vertices (`0..11`), 48 edges, 63 triangles (18 boundary, 45 interior), 27 valid sorted tets;
- Every triangle belongs to 1 (boundary) or 2 (interior) tetrahedra;
- Boundary vertices are `{3..11}` and the boundary `∂(C_3 × D)` is a FULL subcomplex
  (no interior edge, interior triangle, or tetrahedron has all vertices in `{3..11}`);
- Every core vertex `0, 1, 2` has a triangulated 2-sphere link `lk(v) ≅ S^2`;
- Core `[0, 1, 2]` is an empty 3-cycle with exact vertex-link distances `(2, 2, 2)`. -/
def checkSolidTorus : Bool :=
  let tets := solidTorusTets
  let validTets := (tets.length == 27) && checkTetsSortedValid 12 tets
  let tetVerts := tets.foldl (fun acc t =>
    insertNatUnique t.v3 (insertNatUnique t.v2 (insertNatUnique t.v1 (insertNatUnique t.v0 acc)))) []
  let tetVertsExact := tetVerts == List.range 12
  let edges := allEdgesOfTets tets
  let tris := allTrisOfTets tets
  let bdyTris := tris.filter (fun tr => countTriInTets tr tets == 1)
  let intTris := tris.filter (fun tr => countTriInTets tr tets == 2)
  let countsOk := (edges.length == 48) && (tris.length == 63) &&
                  (bdyTris.length == 18) && (intTris.length == 45)
  let bdyEdges := bdyTris.foldl (fun acc (a, b, c) =>
    insertEdgeUnique (a, c) (insertEdgeUnique (b, c) (insertEdgeUnique (a, b) acc))) []
  let bdyTriVerts := bdyTris.foldl (fun acc (a, b, c) =>
    insertNatUnique c (insertNatUnique b (insertNatUnique a acc))) []
  let isBdyV (x : Nat) : Bool := decide (3 ≤ x)
  let bdyVertsOk := (bdyTriVerts == [3, 4, 5, 6, 7, 8, 9, 10, 11]) &&
                    bdyTris.all (fun (a, b, c) => isBdyV a && isBdyV b && isBdyV c)
  let fullEdges := edges.all (fun (a, b) => !(isBdyV a && isBdyV b) || bdyEdges.contains (a, b))
  let fullTris := intTris.all (fun (a, b, c) => !(isBdyV a && isBdyV b && isBdyV c))
  let fullTets := tets.all (fun t => !(isBdyV t.v0 && isBdyV t.v1 && isBdyV t.v2 && isBdyV t.v3))
  let coreLinksS2 := checkVertexLinkS2 tets 0 && checkVertexLinkS2 tets 1 && checkVertexLinkS2 tets 2
  let coreDistOk := checkKnotEmptyTriDist222 tets
  validTets && tetVertsExact && countsOk && bdyVertsOk && fullEdges && fullTris && fullTets && coreLinksS2 && coreDistOk

/-- **Theorem 1.4 (Solid Torus Core Construction):**
The explicit 12-vertex, 27-tetrahedron simplicial solid torus `C_3 × D` has 48 edges, 63 triangles
(18 boundary, 45 interior), a full boundary subcomplex on vertices `{3..11}`, triangulated `S^2`
links at all three core vertices, and an empty triangular core `[0, 1, 2]` with exact vertex-link
distances `(2, 2, 2)`. -/
theorem solidTorus_verified : checkSolidTorus = true := by decide

end Non2LC3SphereCert
