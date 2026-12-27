/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.CertChecker

namespace Non2LC3SphereCert

/-! ### Exact Simplicial Operations Using Primitive `Nat.blt` / `Nat.beq`

Note on formalization boundary:
- Propositional soundness theorems are proved for `replayPachner_sound` (mapping Boolean replay
  to the inductive `PL3SphereCert` relation), `checkTetTree_sound`, and `checkDualEdgesExact_sound`
  (guaranteeing every dual edge has strictly sorted vertices, `u < v < T`, and is a shared face of
  `tets[u]` and `tets[v]`).
- `dualEdgesOfTets` and `complexOfTets` deterministically construct the exact dual graph directly
  from the tetrahedra list (pairing every triangle appearing in exactly two tetrahedra in sorted
  lexicographic triangle order), linking the certified `DualComplex` directly to `tets`.
- The simplicial 3-manifold, orientability, vertex-link `S^2`, and link-distance checks
  (`checkSimplicial3ManifoldCert`, `checkClosedOrientable3ManifoldDirect`, `checkVertexLinkS2`,
  `checkKnotEmptyTriDist222`) are transparent decidable Boolean predicates evaluated inside the
  Lean kernel; the finite combinatorial justification that these checks faithfully encode closed
  orientable simplicial 3-manifolds, connected chi=2 surface (S^2) vertex links, and simplicial
  bistellar flips is given in Section 7 of the accompanying manuscript.
-/

def Tet.valid (V : Nat) (t : Tet) : Bool :=
  Nat.blt t.v0 t.v1 && Nat.blt t.v1 t.v2 && Nat.blt t.v2 t.v3 && Nat.blt t.v3 V

def Tet.lt (s t : Tet) : Bool :=
  if !(Nat.beq s.v0 t.v0) then Nat.blt s.v0 t.v0
  else if !(Nat.beq s.v1 t.v1) then Nat.blt s.v1 t.v1
  else if !(Nat.beq s.v2 t.v2) then Nat.blt s.v2 t.v2
  else Nat.blt s.v3 t.v3

def Tet.beqFast (s t : Tet) : Bool :=
  Nat.beq s.v0 t.v0 && Nat.beq s.v1 t.v1 && Nat.beq s.v2 t.v2 && Nat.beq s.v3 t.v3

theorem Tet.beqFast_eq_true (s t : Tet) : s.beqFast t = true ↔ s = t := by
  cases s; cases t
  simp [Tet.beqFast, Bool.and_eq_true, and_assoc]

def Tet.hasVert (t : Tet) (x : Nat) : Bool :=
  Nat.beq x t.v0 || Nat.beq x t.v1 || Nat.beq x t.v2 || Nat.beq x t.v3

def Tet.hasEdge (t : Tet) (u v : Nat) : Bool :=
  t.hasVert u && t.hasVert v

def Tet.hasTri (t : Tet) (a b c : Nat) : Bool :=
  t.hasVert a && t.hasVert b && t.hasVert c

def Tet.oppIdx (t : Tet) (a b c : Nat) : Nat :=
  if !(Nat.beq t.v0 a || Nat.beq t.v0 b || Nat.beq t.v0 c) then 0
  else if !(Nat.beq t.v1 a || Nat.beq t.v1 b || Nat.beq t.v1 c) then 1
  else if !(Nat.beq t.v2 a || Nat.beq t.v2 b || Nat.beq t.v2 c) then 2
  else 3

def sort4 (a b c d : Nat) : Tet :=
  let (a, b) := if Nat.ble a b then (a, b) else (b, a)
  let (c, d) := if Nat.ble c d then (c, d) else (d, c)
  let (a, c) := if Nat.ble a c then (a, c) else (c, a)
  let (b, d) := if Nat.ble b d then (b, d) else (d, b)
  let (b, c) := if Nat.ble b c then (b, c) else (c, b)
  ⟨a, b, c, d⟩

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (a, b) := if Nat.ble a b then (a, b) else (b, a)
  let (b, c) := if Nat.ble b c then (b, c) else (c, b)
  let (a, b) := if Nat.ble a b then (a, b) else (b, a)
  (a, b, c)

def triLt (p q : Nat × Nat × Nat) : Bool :=
  if !(Nat.beq p.1 q.1) then Nat.blt p.1 q.1
  else if !(Nat.beq p.2.1 q.2.1) then Nat.blt p.2.1 q.2.1
  else Nat.blt p.2.2 q.2.2

def edgeLt (p q : Nat × Nat) : Bool :=
  if !(Nat.beq p.1 q.1) then Nat.blt p.1 q.1
  else Nat.blt p.2 q.2

/-! ### Deterministic Dual-Graph Derivation Directly From Tetrahedra (`complexOfTets`) -/

abbrev TriInc := (Nat × Nat × Nat) × Nat

def triIncLe (p q : TriInc) : Bool :=
  if !(Nat.beq p.1.1 q.1.1) then Nat.blt p.1.1 q.1.1
  else if !(Nat.beq p.1.2.1 q.1.2.1) then Nat.blt p.1.2.1 q.1.2.1
  else if !(Nat.beq p.1.2.2 q.1.2.2) then Nat.blt p.1.2.2 q.1.2.2
  else Nat.ble p.2 q.2

def mergeTriIncFuel : Nat → List TriInc → List TriInc → List TriInc
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if triIncLe x y then x :: mergeTriIncFuel fuel xs (y :: ys)
    else y :: mergeTriIncFuel fuel (x :: xs) ys

def mergeTriInc (xs ys : List TriInc) : List TriInc :=
  mergeTriIncFuel (xs.length + ys.length) xs ys

def mergeAdjacentRunsAux : Option (List TriInc) → List (List TriInc) → List (List TriInc)
  | none, [] => []
  | some x, [] => [x]
  | none, x :: rest => mergeAdjacentRunsAux (some x) rest
  | some x, y :: rest => mergeTriInc x y :: mergeAdjacentRunsAux none rest

def mergeAllRuns : Nat → List (List TriInc) → List TriInc
  | _, [] => []
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, runs => mergeAllRuns fuel (mergeAdjacentRunsAux none runs)

def collectTriIncsAux : Nat → List Tet → List (List TriInc) → List (List TriInc)
  | _, [], acc => acc
  | tid, t :: rest, acc =>
    let f0 : TriInc := ((t.v0, t.v1, t.v2), tid)
    let f1 : TriInc := ((t.v0, t.v1, t.v3), tid)
    let f2 : TriInc := ((t.v0, t.v2, t.v3), tid)
    let f3 : TriInc := ((t.v1, t.v2, t.v3), tid)
    collectTriIncsAux (tid + 1) rest ([f0, f1, f2, f3] :: acc)

def pairSortedTriIncsAux : Option TriInc → List TriInc → List DualEdge
  | _, [] => []
  | none, x :: xs => pairSortedTriIncsAux (some x) xs
  | some ((a1, b1, c1), t1), ((a2, b2, c2), t2) :: xs =>
    if Nat.beq a1 a2 && Nat.beq b1 b2 && Nat.beq c1 c2 then
      ⟨t1, t2, a1, b1, c1⟩ :: pairSortedTriIncsAux none xs
    else
      pairSortedTriIncsAux (some ((a2, b2, c2), t2)) xs

def pairSortedTriIncs (xs : List TriInc) : List DualEdge :=
  pairSortedTriIncsAux none xs

/-- Deterministically derive the canonical sorted dual-edge list directly from `tets`.
Each tetrahedron `tid` contributes its 4 sorted triangles; bottom-up merge sort groups
identical triangles in lexicographic order `(a, b, c)` with `t1 < t2`, pairing every
shared triangle into a `DualEdge ⟨t1, t2, a, b, c⟩`. -/
def dualEdgesOfTets (tets : List Tet) : List DualEdge :=
  let runs := collectTriIncsAux 0 tets []
  let sorted := mergeAllRuns (runs.length + 1) runs
  pairSortedTriIncs sorted

/-- Construct the canonical `DualComplex` directly from `(V, tets)`. -/
def complexOfTets (V : Nat) (tets : List Tet) : DualComplex :=
  { numVerts := V, numTets := tets.length, edges := dualEdgesOfTets tets }

/-! ### Exact Simplicial 3-Manifold, Dual-Graph, Orientability, and Vertex-Link `S^2` Checks -/

def checkTetsSortedValid (V : Nat) : List Tet → Bool
  | [] => true
  | [t] => t.valid V
  | t1 :: t2 :: rest => t1.valid V && t1.lt t2 && checkTetsSortedValid V (t2 :: rest)

def checkTetTreeAux (d : Nat) (tree : BTree Tet) : Nat → List Tet → Bool
  | _, [] => true
  | idx, t :: rest => (BTree.get ⟨0, 0, 0, 0⟩ d tree idx).beqFast t && checkTetTreeAux d tree (idx + 1) rest

theorem checkTetTreeAux_sound (d : Nat) (tree : BTree Tet) :
    ∀ (l : List Tet) (idx i : Nat),
      checkTetTreeAux d tree idx l = true →
      idx ≤ i → i < idx + l.length →
      some (BTree.get ⟨0, 0, 0, 0⟩ d tree i) = l[i - idx]? := by
  intro l
  induction l with
  | nil =>
    intro idx i _ _ hlt
    simp at hlt
    omega
  | cons t rest ih =>
    intro idx i hchk hle hlt
    simp only [checkTetTreeAux, Bool.and_eq_true, Tet.beqFast_eq_true] at hchk
    by_cases hEq : i = idx
    · subst hEq
      simpa using congrArg some hchk.1
    · have hgt : idx + 1 ≤ i := by omega
      have hlt' : i < (idx + 1) + rest.length := by simp at hlt; omega
      have hres := ih (idx + 1) i hchk.2 hgt hlt'
      have hidx : i - idx = (i - (idx + 1)) + 1 := by omega
      rw [hidx]
      simpa using hres

theorem checkTetTree_sound (d : Nat) (tree : BTree Tet) (tets : List Tet)
    (hchk : checkTetTreeAux d tree 0 tets = true) :
    ∀ i, i < tets.length → some (BTree.get ⟨0, 0, 0, 0⟩ d tree i) = tets[i]? := by
  intro i hlt
  have h := checkTetTreeAux_sound d tree tets 0 i hchk (Nat.zero_le _) (by simpa using hlt)
  simpa using h

def checkDualEdgesExactAux (V T tetDepth : Nat) (tetTree : BTree Tet) :
    Option (Nat × Nat × Nat) → List DualEdge → Bool
  | _, [] => true
  | prev, e :: rest =>
    let tri := (e.a, e.b, e.c)
    let triValid := Nat.blt e.a e.b && Nat.blt e.b e.c && Nat.blt e.c V
    let ordOk := match prev with | none => true | some p => triLt p tri
    let endOk := Nat.blt e.u e.v && Nat.blt e.v T
    let tu := BTree.get ⟨0, 0, 0, 0⟩ tetDepth tetTree e.u
    let tv := BTree.get ⟨0, 0, 0, 0⟩ tetDepth tetTree e.v
    let incOk := tu.hasTri e.a e.b e.c && tv.hasTri e.a e.b e.c
    triValid && ordOk && endOk && incOk && checkDualEdgesExactAux V T tetDepth tetTree (some tri) rest

/-- Soundness of `checkDualEdgesExactAux`: every edge in `edges` has strictly sorted valid
triangle vertices `e.a < e.b < e.c < V`, strictly ordered tetrahedron indices `e.u < e.v < T`,
and both tetrahedra `tets[e.u]` and `tets[e.v]` contain the triangle `{e.a, e.b, e.c}`. -/
theorem checkDualEdgesExact_sound (V tetDepth : Nat) (tets : List Tet) (tetTree : BTree Tet)
    (hTree : checkTetTreeAux tetDepth tetTree 0 tets = true) :
    ∀ (edges : List DualEdge) (prev : Option (Nat × Nat × Nat)),
      checkDualEdgesExactAux V tets.length tetDepth tetTree prev edges = true →
      ∀ e ∈ edges,
        e.a < e.b ∧ e.b < e.c ∧ e.c < V ∧ e.u < e.v ∧ e.v < tets.length ∧
        (∃ tu tv, tets[e.u]? = some tu ∧ tets[e.v]? = some tv ∧
          tu.hasTri e.a e.b e.c = true ∧ tv.hasTri e.a e.b e.c = true) := by
  intro edges
  induction edges with
  | nil => intro _ _ e hm; cases hm
  | cons e rest ih =>
    intro prev hchk x hmem
    simp only [checkDualEdgesExactAux, Bool.and_eq_true] at hchk
    cases hmem with
    | head =>
      have hab : e.a < e.b := Nat.blt_eq.mp hchk.1.1.1.1.1.1
      have hbc : e.b < e.c := Nat.blt_eq.mp hchk.1.1.1.1.1.2
      have hcV : e.c < V := Nat.blt_eq.mp hchk.1.1.1.1.2
      have huv : e.u < e.v := Nat.blt_eq.mp hchk.1.1.2.1
      have hvT : e.v < tets.length := Nat.blt_eq.mp hchk.1.1.2.2
      have huT : e.u < tets.length := Nat.lt_trans huv hvT
      have htu := (checkTetTree_sound tetDepth tetTree tets hTree e.u huT).symm
      have htv := (checkTetTree_sound tetDepth tetTree tets hTree e.v hvT).symm
      exact ⟨hab, hbc, hcV, huv, hvT,
        ⟨_, _, htu, htv, hchk.1.2.1, hchk.1.2.2⟩⟩
    | tail _ hm =>
      exact ih (some (e.a, e.b, e.c)) hchk.2 x hm

def checkOrientable (tetDepth : Nat) (tetTree : BTree Tet) (orientTree : BTree Sign) :
    List DualEdge → Bool
  | [] => true
  | e :: rest =>
    let tu := BTree.get ⟨0, 0, 0, 0⟩ tetDepth tetTree e.u
    let tv := BTree.get ⟨0, 0, 0, 0⟩ tetDepth tetTree e.v
    let iu := tu.oppIdx e.a e.b e.c
    let iw := tv.oppIdx e.a e.b e.c
    let ou := BTree.get Sign.pos tetDepth orientTree e.u
    let ow := BTree.get Sign.pos tetDepth orientTree e.v
    let parityFlip := match (iu + iw) % 2 with | 0 => Sign.neg | _ => Sign.pos
    (ow == Sign.mul ou parityFlip) && checkOrientable tetDepth tetTree orientTree rest

def insertNatUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if Nat.beq x y then y :: ys
    else if Nat.blt x y then x :: y :: ys
    else y :: insertNatUnique x ys

def insertEdgeUnique (e : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [e]
  | f :: fs =>
    if Nat.beq e.1 f.1 && Nat.beq e.2 f.2 then f :: fs
    else if edgeLt e f then e :: f :: fs
    else f :: insertEdgeUnique e fs

def linkTrisOf (v : Nat) : List Tet → List (Nat × Nat × Nat)
  | [] => []
  | t :: rest =>
    let tail := linkTrisOf v rest
    if Nat.beq v t.v0 then (t.v1, t.v2, t.v3) :: tail
    else if Nat.beq v t.v1 then (t.v0, t.v2, t.v3) :: tail
    else if Nat.beq v t.v2 then (t.v0, t.v1, t.v3) :: tail
    else if Nat.beq v t.v3 then (t.v0, t.v1, t.v2) :: tail
    else tail

def countEdgeInLinkTris (e : Nat × Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (a, b, c) :: rest =>
    let hit :=
      if (Nat.beq e.1 a && Nat.beq e.2 b) ||
         (Nat.beq e.1 b && Nat.beq e.2 c) ||
         (Nat.beq e.1 a && Nat.beq e.2 c) then 1 else 0
    hit + countEdgeInLinkTris e rest

def oppEdgesInLink (u : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b, c) :: rest =>
    let tail := oppEdgesInLink u rest
    if Nat.beq u a then (b, c) :: tail
    else if Nat.beq u b then (a, c) :: tail
    else if Nat.beq u c then (a, b) :: tail
    else tail

def walkCycleAux (adj : List (Nat × Nat)) (start : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, prev, curr, steps =>
    let nbs := adj.foldl (fun acc (p : Nat × Nat) =>
      if Nat.beq p.1 curr then p.2 :: acc
      else if Nat.beq p.2 curr then p.1 :: acc
      else acc) []
    match nbs with
    | [n1, n2] =>
      let nxt := if Nat.beq n1 prev then n2 else if Nat.beq n2 prev then n1 else n1
      if Nat.beq nxt start then
        Nat.beq steps adj.length
      else
        walkCycleAux adj start fuel curr nxt (steps + 1)
    | _ => false

def isSingleCycle (edges : List (Nat × Nat)) : Bool :=
  match edges with
  | [] => false
  | (a, b) :: _ =>
    if Nat.blt edges.length 3 then false
    else walkCycleAux edges a edges.length a b 2

def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || natListContains x ys

def bfsReach (edges : List (Nat × Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, visited, _ => visited
  | _, visited, [] => visited
  | fuel + 1, visited, cur :: queue =>
    let nbs := edges.foldl (fun acc (p : Nat × Nat) =>
      if Nat.beq p.1 cur then p.2 :: acc
      else if Nat.beq p.2 cur then p.1 :: acc
      else acc) []
    let (vis', q') := nbs.foldl (fun (vq : List Nat × List Nat) w =>
      if natListContains w vq.1 then vq else (w :: vq.1, vq.2 ++ [w])) (visited, queue)
    bfsReach edges fuel vis' q'

/-- Direct vertex-link `S^2` check (used on small complexes such as `SolidTorus` and `C_4 * C_6`). -/
def checkVertexLinkS2 (tets : List Tet) (v : Nat) : Bool :=
  let tris := linkTrisOf v tets
  if tris.isEmpty then false
  else
    let verts := tris.foldl (fun acc (a, b, c) =>
      insertNatUnique c (insertNatUnique b (insertNatUnique a acc))) []
    let edges := tris.foldl (fun acc (a, b, c) =>
      insertEdgeUnique (a, c) (insertEdgeUnique (b, c) (insertEdgeUnique (a, b) acc))) []
    let edgesOk := edges.all (fun e => Nat.beq (countEdgeInLinkTris e tris) 2)
    let cyclesOk := verts.all (fun u => isSingleCycle (oppEdgesInLink u tris))
    let connOk := match verts with
      | [] => false
      | v0 :: _ => Nat.beq (bfsReach edges (verts.length + 1) [v0] [v0]).length verts.length
    let chiOk := Nat.beq (verts.length + tris.length) (edges.length + 2)
    edgesOk && cyclesOk && connOk && chiOk

/-- Direct closed orientable simplicial 3-manifold check with all `V` vertex links `S^2`,
using the tetrahedra-derived dual graph `dualEdgesOfTets tets` (used for `C_4 * C_6`). -/
def checkClosedOrientable3ManifoldDirect (V : Nat) (tets : List Tet) (orient : List Sign) : Bool :=
  let T := tets.length
  let dual := dualEdgesOfTets tets
  let validTets := checkTetsSortedValid V tets && Nat.beq orient.length T
  let dualLenOk := Nat.beq dual.length (2 * T)
  let dualExact := dual.all (fun e =>
    Nat.blt e.u e.v && Nat.blt e.v T &&
    match tets[e.u]?, tets[e.v]? with
    | some tu, some tv => tu.hasTri e.a e.b e.c && tv.hasTri e.a e.b e.c
    | _, _ => false)
  let orientOk := dual.all (fun e =>
    match tets[e.u]?, tets[e.v]?, orient[e.u]?, orient[e.v]? with
    | some tu, some tv, some ou, some ow =>
      let iu := tu.oppIdx e.a e.b e.c
      let iw := tv.oppIdx e.a e.b e.c
      let parityFlip := match (iu + iw) % 2 with | 0 => Sign.neg | _ => Sign.pos
      ow == Sign.mul ou parityFlip
    | _, _, _, _ => false)
  let linksOk := (List.range V).all (fun v => checkVertexLinkS2 tets v)
  validTets && dualLenOk && dualExact && orientOk && linksOk

/-- Compact vertex-link `S^2` certificate for a single vertex `v`. -/
structure VertexLinkS2Cert where
  v : Nat
  triTets : List (Nat × Nat × Nat × Nat)
  rings : List (Nat × List Nat)
  bfsParents : List (Nat × Nat × Nat)

def checkLinkTriTets (v tetDepth : Nat) (tetTree : BTree Tet) :
    Option (Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | prev, (tid, a, b, c) :: rest =>
    let tri := (a, b, c)
    let ordOk := match prev with | none => true | some p => triLt p tri
    let triOk := Nat.blt a b && Nat.blt b c && !(Nat.beq v a) && !(Nat.beq v b) && !(Nat.beq v c)
    let tetOk := (BTree.get ⟨0, 0, 0, 0⟩ tetDepth tetTree tid).beqFast (sort4 v a b c)
    ordOk && triOk && tetOk && checkLinkTriTets v tetDepth tetTree (some tri) rest

def triInLinkTets (a b c : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, x, y, z) :: rest =>
    (Nat.beq a x && Nat.beq b y && Nat.beq c z) || triInLinkTets a b c rest

def listAllDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(natListContains x xs) && listAllDistinctNat xs

def checkRingTris (u first : Nat) (tris : List (Nat × Nat × Nat × Nat)) : List Nat → Bool
  | [] => false
  | [last] =>
    let (a, b, c) := sort3 u last first
    triInLinkTets a b c tris
  | w1 :: w2 :: rest =>
    let (a, b, c) := sort3 u w1 w2
    triInLinkTets a b c tris && checkRingTris u first tris (w2 :: rest)

def checkRingsAux (tris : List (Nat × Nat × Nat × Nat)) :
    Option Nat → List (Nat × List Nat) → Nat → Option Nat
  | _, [], degSum => some degSum
  | prevU, (u, ring) :: rest, degSum =>
    let ordOk := match prevU with | none => true | some p => Nat.blt p u
    let lenOk := Nat.ble 3 ring.length
    let distOk := listAllDistinctNat ring
    let trisOk := match ring with
      | [] => false
      | w0 :: _ => checkRingTris u w0 tris ring
    if ordOk && lenOk && distOk && trisOk then
      checkRingsAux tris (some u) rest (degSum + ring.length)
    else
      none

def ringContainsEdge (rings : List (Nat × List Nat)) (u w : Nat) : Bool :=
  rings.any (fun p => Nat.beq p.1 u && natListContains w p.2)

def findDepth (bfs : List (Nat × Nat × Nat)) (u : Nat) : Option Nat :=
  match bfs with
  | [] => none
  | (x, _, d) :: rest => if Nat.beq x u then some d else findDepth rest u

def checkBfsConn (rings : List (Nat × List Nat)) (bfs : List (Nat × Nat × Nat)) : Bool :=
  Nat.beq bfs.length rings.length &&
  rings.all (fun (u, _) => (findDepth bfs u).isSome) &&
  match bfs with
  | [] => false
  | (_, _, d0) :: rest =>
    Nat.beq d0 0 &&
    rest.all (fun (u, par, d) =>
      match findDepth bfs par with
      | none => false
      | some dp => Nat.blt dp d && ringContainsEdge rings u par)

/-- Verify one vertex link `lk(v)` is a triangulated 2-sphere via explicit triangle-incidence,
vertex-ring, and BFS connectivity certificates (worst-case quadratic in link size due to list scans). -/
def checkVertexLinkS2Cert (tetDepth : Nat) (tetTree : BTree Tet) (c : VertexLinkS2Cert) : Bool :=
  let F := c.triTets.length
  let V := c.rings.length
  let trisOk := !(c.triTets.isEmpty) && checkLinkTriTets c.v tetDepth tetTree none c.triTets
  let ringsOk := match checkRingsAux c.triTets none c.rings 0 with
    | none => false
    | some degSum => Nat.beq degSum (3 * F)
  let chiOk := Nat.beq (2 * V) (F + 4)
  let connOk := checkBfsConn c.rings c.bfsParents
  trisOk && ringsOk && chiOk && connOk

/-- Verify ALL `V` vertex links `0..V-1` are triangulated 2-spheres AND total link triangles `= 4 * T`. -/
def checkAllVertexLinksS2CertAux (tetDepth : Nat) (tetTree : BTree Tet) :
    Nat → List VertexLinkS2Cert → Nat → Option Nat
  | _, [], totalF => some totalF
  | expectedV, c :: rest, totalF =>
    if Nat.beq c.v expectedV && checkVertexLinkS2Cert tetDepth tetTree c then
      checkAllVertexLinksS2CertAux tetDepth tetTree (expectedV + 1) rest (totalF + c.triTets.length)
    else
      none

def checkSimplicial3ManifoldCert (V T tetDepth : Nat) (tets : List Tet) (tetTree : BTree Tet)
    (edges : List DualEdge) (orientTree : BTree Sign) (linkCerts : List VertexLinkS2Cert) : Bool :=
  Nat.beq tets.length T &&
  Nat.beq edges.length (2 * T) &&
  Nat.beq linkCerts.length V &&
  checkTetsSortedValid V tets &&
  checkTetTreeAux tetDepth tetTree 0 tets &&
  checkDualEdgesExactAux V T tetDepth tetTree none edges &&
  checkOrientable tetDepth tetTree orientTree edges &&
  linkCerts.all (fun c => c.triTets.all (fun x => Nat.blt x.1 T)) &&
  match checkAllVertexLinksS2CertAux tetDepth tetTree 0 linkCerts 0 with
  | none => false
  | some totalF => Nat.beq totalF (4 * T)

/-- Exact BFS distance in the 1-skeleton of `lk(v)` between vertices `src` and `dst`. -/
def bfsDistAux (edges : List (Nat × Nat)) (dst : Nat) : Nat → List Nat → List (Nat × Nat) → Option Nat
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, visited, (cur, d) :: queue =>
    if Nat.beq cur dst then some d
    else
      let nbs := edges.foldl (fun acc (p : Nat × Nat) =>
        if Nat.beq p.1 cur then p.2 :: acc
        else if Nat.beq p.2 cur then p.1 :: acc
        else acc) []
      let (vis', q') := nbs.foldl (fun (vq : List Nat × List (Nat × Nat)) w =>
        if natListContains w vq.1 then vq else (w :: vq.1, vq.2 ++ [(w, d + 1)])) (visited, queue)
      bfsDistAux edges dst fuel vis' q'

def linkDist (tets : List Tet) (v src dst : Nat) : Option Nat :=
  let tris := linkTrisOf v tets
  let edges := tris.foldl (fun acc (a, b, c) =>
    insertEdgeUnique (a, c) (insertEdgeUnique (b, c) (insertEdgeUnique (a, b) acc))) []
  bfsDistAux edges dst (edges.length + 2) [src] [(src, 0)]

def checkKnotEmptyTriDist222 (tets : List Tet) : Bool :=
  let hasE01 := tets.any (fun t => t.hasEdge 0 1)
  let hasE12 := tets.any (fun t => t.hasEdge 1 2)
  let hasE02 := tets.any (fun t => t.hasEdge 0 2)
  let noTri012 := !(tets.any (fun t => t.hasTri 0 1 2))
  let d0 := linkDist tets 0 1 2 == some 2
  let d1 := linkDist tets 1 0 2 == some 2
  let d2 := linkDist tets 2 0 1 == some 2
  hasE01 && hasE12 && hasE02 && noTri012 && d0 && d1 && d2

/-! ### Exact Simplicial Pachner Bistellar Flips (`4-1`, `3-2`, `2-3`) to `∂Δ^4` -/

inductive PachnerMove where
  | m41 (v a b c d : Nat)
  | m32 (u v a b c : Nat)
  | m23 (a b c u v : Nat)
  deriving DecidableEq, Repr

def apply41 (v a b c d : Nat) (K : List Tet) : Option (List Tet) :=
  if !(Nat.blt a b && Nat.blt b c && Nat.blt c d &&
       !(Nat.beq v a) && !(Nat.beq v b) && !(Nat.beq v c) && !(Nat.beq v d)) then none
  else
    let t0 := sort4 v b c d
    let t1 := sort4 v a c d
    let t2 := sort4 v a b d
    let t3 := sort4 v a b c
    let newTet : Tet := ⟨a, b, c, d⟩
    let rec go : List Tet → Bool → Bool → Bool → Bool → List Tet → Option (List Tet)
      | [], h0, h1, h2, h3, acc =>
        if h0 && h1 && h2 && h3 then some (newTet :: acc) else none
      | t :: rest, h0, h1, h2, h3, acc =>
        if t.beqFast newTet then none
        else if t.hasVert v then
          if t.beqFast t0 && !h0 then go rest true h1 h2 h3 acc
          else if t.beqFast t1 && !h1 then go rest h0 true h2 h3 acc
          else if t.beqFast t2 && !h2 then go rest h0 h1 true h3 acc
          else if t.beqFast t3 && !h3 then go rest h0 h1 h2 true acc
          else none
        else
          go rest h0 h1 h2 h3 (t :: acc)
    go K false false false false []

def apply32 (u v a b c : Nat) (K : List Tet) : Option (List Tet) :=
  if !(Nat.blt u v && Nat.blt a b && Nat.blt b c &&
       !(Nat.beq u a) && !(Nat.beq u b) && !(Nat.beq u c) &&
       !(Nat.beq v a) && !(Nat.beq v b) && !(Nat.beq v c)) then none
  else
    let t0 := sort4 u v a b
    let t1 := sort4 u v b c
    let t2 := sort4 u v a c
    let n0 := sort4 u a b c
    let n1 := sort4 v a b c
    let rec go : List Tet → Bool → Bool → Bool → List Tet → Option (List Tet)
      | [], h0, h1, h2, acc =>
        if h0 && h1 && h2 then some (n0 :: n1 :: acc) else none
      | t :: rest, h0, h1, h2, acc =>
        if t.hasTri a b c then none
        else if t.hasEdge u v then
          if t.beqFast t0 && !h0 then go rest true h1 h2 acc
          else if t.beqFast t1 && !h1 then go rest h0 true h2 acc
          else if t.beqFast t2 && !h2 then go rest h0 h1 true acc
          else none
        else
          go rest h0 h1 h2 (t :: acc)
    go K false false false []

def apply23 (a b c u v : Nat) (K : List Tet) : Option (List Tet) :=
  if !(Nat.blt a b && Nat.blt b c && Nat.blt u v &&
       !(Nat.beq u a) && !(Nat.beq u b) && !(Nat.beq u c) &&
       !(Nat.beq v a) && !(Nat.beq v b) && !(Nat.beq v c)) then none
  else
    let t0 := sort4 u a b c
    let t1 := sort4 v a b c
    let n0 := sort4 u v a b
    let n1 := sort4 u v b c
    let n2 := sort4 u v a c
    let rec go : List Tet → Bool → Bool → List Tet → Option (List Tet)
      | [], h0, h1, acc =>
        if h0 && h1 then some (n0 :: n1 :: n2 :: acc) else none
      | t :: rest, h0, h1, acc =>
        if t.hasEdge u v then none
        else if t.hasTri a b c then
          if t.beqFast t0 && !h0 then go rest true h1 acc
          else if t.beqFast t1 && !h1 then go rest h0 true acc
          else none
        else
          go rest h0 h1 (t :: acc)
    go K false false []

def applyPachnerStep (K : List Tet) : PachnerMove → Option (List Tet)
  | PachnerMove.m41 v a b c d => apply41 v a b c d K
  | PachnerMove.m32 u v a b c => apply32 u v a b c K
  | PachnerMove.m23 a b c u v => apply23 a b c u v K

def tetListContains (x : Tet) : List Tet → Bool
  | [] => false
  | y :: ys => x.beqFast y || tetListContains x ys

def isBoundaryDelta4 (K : List Tet) : Bool :=
  if !(Nat.beq K.length 5) then false
  else
    let vs := K.foldl (fun acc t =>
      insertNatUnique t.v3 (insertNatUnique t.v2 (insertNatUnique t.v1 (insertNatUnique t.v0 acc)))) []
    match vs with
    | [a, b, c, d, e] =>
      tetListContains ⟨b, c, d, e⟩ K &&
      tetListContains ⟨a, c, d, e⟩ K &&
      tetListContains ⟨a, b, d, e⟩ K &&
      tetListContains ⟨a, b, c, e⟩ K &&
      tetListContains ⟨a, b, c, d⟩ K
    | _ => false

inductive PL3SphereCert : List Tet → Prop where
  | base {K : List Tet} (h : isBoundaryDelta4 K = true) : PL3SphereCert K
  | step {K K' : List Tet} {m : PachnerMove}
      (hStep : applyPachnerStep K m = some K')
      (hRest : PL3SphereCert K') : PL3SphereCert K

def replayPachner (K : List Tet) : List PachnerMove → Bool
  | [] => isBoundaryDelta4 K
  | m :: rest =>
    match applyPachnerStep K m with
    | none => false
    | some K' => replayPachner K' rest

theorem replayPachner_sound :
    ∀ (moves : List PachnerMove) (K : List Tet),
      replayPachner K moves = true → PL3SphereCert K := by
  intro moves
  induction moves with
  | nil =>
    intro K h
    exact PL3SphereCert.base h
  | cons m rest ih =>
    intro K h
    simp only [replayPachner] at h
    cases hStep : applyPachnerStep K m with
    | none => rw [hStep] at h; cases h
    | some K' =>
      rw [hStep] at h
      exact PL3SphereCert.step hStep (ih K' h)

/-! ### Regression Test: Padding-Leaf Bounds Guard in `checkSimplicial3ManifoldCert` -/

private def btreeOfListAux {α : Type} (default : α) (xs : List α) : Nat → Nat → Nat → BTree α
  | 0, idx, _ => BTree.leaf (xs[idx]?.getD default)
  | d + 1, idx, stride =>
    BTree.node
      (btreeOfListAux default xs d idx (stride * 2))
      (btreeOfListAux default xs d (idx + stride) (stride * 2))

private def paddingLeafTets : List Tet :=
  [⟨0,1,2,3⟩, ⟨0,1,2,4⟩, ⟨0,1,3,4⟩, ⟨0,2,3,4⟩, ⟨0,5,6,7⟩, ⟨0,5,6,8⟩, ⟨0,5,7,8⟩, ⟨0,6,7,8⟩,
   ⟨1,2,3,5⟩, ⟨1,2,4,5⟩, ⟨1,3,4,5⟩, ⟨2,3,4,6⟩, ⟨2,3,5,6⟩, ⟨2,4,5,6⟩, ⟨3,4,5,7⟩, ⟨3,4,6,7⟩,
   ⟨3,5,6,7⟩, ⟨4,5,6,8⟩, ⟨4,5,7,8⟩, ⟨4,6,7,8⟩]

private def paddingLeafPadTets : List Tet :=
  [⟨0,1,2,3⟩, ⟨0,1,2,5⟩, ⟨0,1,3,4⟩, ⟨0,1,4,5⟩, ⟨0,2,3,6⟩, ⟨0,2,5,6⟩, ⟨0,3,4,6⟩, ⟨0,4,5,6⟩]

private def paddingLeafTetTree : BTree Tet :=
  btreeOfListAux ⟨0, 0, 0, 0⟩ (paddingLeafTets ++ paddingLeafPadTets) 5 0 1

private def paddingLeafOrientTree : BTree Sign :=
  btreeOfListAux Sign.pos
    [Sign.pos, Sign.neg, Sign.pos, Sign.neg, Sign.neg, Sign.pos, Sign.neg, Sign.pos,
     Sign.pos, Sign.neg, Sign.pos, Sign.neg, Sign.pos, Sign.neg, Sign.pos, Sign.neg,
     Sign.pos, Sign.neg, Sign.pos, Sign.neg] 5 0 1

private def paddingLeafLinkCerts : List VertexLinkS2Cert := [
  ⟨0, [(20,1,2,3), (21,1,2,5), (22,1,3,4), (23,1,4,5), (24,2,3,6), (25,2,5,6), (26,3,4,6), (27,4,5,6)],
      [(1, [2, 3, 4, 5]), (2, [1, 3, 6, 5]), (3, [1, 2, 6, 4]), (4, [1, 3, 6, 5]), (5, [1, 2, 6, 4]), (6, [2, 3, 4, 5])],
      [(1,1,0), (2,1,1), (3,1,1), (4,1,1), (5,1,1), (6,2,2)]⟩,
  ⟨1, [(0,0,2,3), (1,0,2,4), (2,0,3,4), (8,2,3,5), (9,2,4,5), (10,3,4,5)],
      [(0, [2, 3, 4]), (2, [0, 3, 5, 4]), (3, [0, 2, 5, 4]), (4, [0, 2, 5, 3]), (5, [2, 3, 4])],
      [(0,0,0), (2,0,1), (3,0,1), (4,0,1), (5,2,2)]⟩,
  ⟨2, [(0,0,1,3), (1,0,1,4), (3,0,3,4), (8,1,3,5), (9,1,4,5), (11,3,4,6), (12,3,5,6), (13,4,5,6)],
      [(0, [1, 3, 4]), (1, [0, 3, 5, 4]), (3, [0, 1, 5, 6, 4]), (4, [0, 1, 5, 6, 3]), (5, [1, 3, 6, 4]), (6, [3, 4, 5])],
      [(0,0,0), (1,0,1), (3,0,1), (4,0,1), (5,1,2), (6,3,2)]⟩,
  ⟨3, [(0,0,1,2), (2,0,1,4), (3,0,2,4), (8,1,2,5), (10,1,4,5), (11,2,4,6), (12,2,5,6), (14,4,5,7), (15,4,6,7), (16,5,6,7)],
      [(0, [1, 2, 4]), (1, [0, 2, 5, 4]), (2, [0, 1, 5, 6, 4]), (4, [0, 1, 5, 7, 6, 2]), (5, [1, 2, 6, 7, 4]), (6, [2, 4, 7, 5]), (7, [4, 5, 6])],
      [(0,0,0), (1,0,1), (2,0,1), (4,0,1), (5,1,2), (6,2,2), (7,4,2)]⟩,
  ⟨4, [(1,0,1,2), (2,0,1,3), (3,0,2,3), (9,1,2,5), (10,1,3,5), (11,2,3,6), (13,2,5,6), (14,3,5,7), (15,3,6,7), (17,5,6,8), (18,5,7,8), (19,6,7,8)],
      [(0, [1, 2, 3]), (1, [0, 2, 5, 3]), (2, [0, 1, 5, 6, 3]), (3, [0, 1, 5, 7, 6, 2]), (5, [1, 2, 6, 8, 7, 3]), (6, [2, 3, 7, 8, 5]), (7, [3, 5, 8, 6]), (8, [5, 6, 7])],
      [(0,0,0), (1,0,1), (2,0,1), (3,0,1), (5,1,2), (6,2,2), (7,3,2), (8,5,3)]⟩,
  ⟨5, [(4,0,6,7), (5,0,6,8), (6,0,7,8), (8,1,2,3), (9,1,2,4), (10,1,3,4), (12,2,3,6), (13,2,4,6), (14,3,4,7), (16,3,6,7), (17,4,6,8), (18,4,7,8)],
      [(0, [6, 7, 8]), (1, [2, 3, 4]), (2, [1, 3, 6, 4]), (3, [1, 2, 6, 7, 4]), (4, [1, 2, 6, 8, 7, 3]), (6, [0, 7, 3, 2, 4, 8]), (7, [0, 6, 3, 4, 8]), (8, [0, 6, 4, 7])],
      [(0,0,0), (6,0,1), (7,0,1), (8,0,1), (2,6,2), (3,6,2), (4,6,2), (1,2,3)]⟩,
  ⟨6, [(4,0,5,7), (5,0,5,8), (7,0,7,8), (11,2,3,4), (12,2,3,5), (13,2,4,5), (15,3,4,7), (16,3,5,7), (17,4,5,8), (19,4,7,8)],
      [(0, [5, 7, 8]), (2, [3, 4, 5]), (3, [2, 4, 7, 5]), (4, [2, 3, 7, 8, 5]), (5, [0, 7, 3, 2, 4, 8]), (7, [0, 5, 3, 4, 8]), (8, [0, 5, 4, 7])],
      [(0,0,0), (5,0,1), (7,0,1), (8,0,1), (2,5,2), (3,5,2), (4,5,2)]⟩,
  ⟨7, [(4,0,5,6), (6,0,5,8), (7,0,6,8), (14,3,4,5), (15,3,4,6), (16,3,5,6), (18,4,5,8), (19,4,6,8)],
      [(0, [5, 6, 8]), (3, [4, 5, 6]), (4, [3, 5, 8, 6]), (5, [0, 6, 3, 4, 8]), (6, [0, 5, 3, 4, 8]), (8, [0, 5, 4, 6])],
      [(0,0,0), (5,0,1), (6,0,1), (8,0,1), (3,5,2), (4,5,2)]⟩,
  ⟨8, [(5,0,5,6), (6,0,5,7), (7,0,6,7), (17,4,5,6), (18,4,5,7), (19,4,6,7)],
      [(0, [5, 6, 7]), (4, [5, 6, 7]), (5, [0, 6, 4, 7]), (6, [0, 5, 4, 7]), (7, [0, 5, 4, 6])],
      [(0,0,0), (5,0,1), (6,0,1), (7,0,1), (4,5,2)]⟩
]

/-- Regression test: a 9-vertex, 20-tetrahedron orientable pseudomanifold whose vertex 0 has a
disconnected link (two disjoint tetrahedral boundaries, so `checkVertexLinkS2 ... 0 = false`),
paired with a fabricated octahedral link certificate referencing padding leaves `20..27` of a
depth-5 lookup tree. Every auxiliary check passes, yet `checkSimplicial3ManifoldCert` rejects it
via the `tid < T` bounds guard. -/
theorem paddingLeafCounterexample_rejected :
    checkTetsSortedValid 9 paddingLeafTets = true ∧
    checkTetTreeAux 5 paddingLeafTetTree 0 paddingLeafTets = true ∧
    checkDualEdgesExactAux 9 20 5 paddingLeafTetTree none (dualEdgesOfTets paddingLeafTets) = true ∧
    checkOrientable 5 paddingLeafTetTree paddingLeafOrientTree (dualEdgesOfTets paddingLeafTets) = true ∧
    checkAllVertexLinksS2CertAux 5 paddingLeafTetTree 0 paddingLeafLinkCerts 0 = some 80 ∧
    checkVertexLinkS2 paddingLeafTets 0 = false ∧
    checkSimplicial3ManifoldCert 9 20 5 paddingLeafTets paddingLeafTetTree
      (dualEdgesOfTets paddingLeafTets) paddingLeafOrientTree paddingLeafLinkCerts = false := by
  decide

end Non2LC3SphereCert
