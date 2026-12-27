/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.F3Obstruction

namespace Non2LC3SphereCert

/-- A sorted 4-vertex tetrahedron `{v0 < v1 < v2 < v3}`. -/
structure Tet where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  deriving DecidableEq, Repr

def Tet.cornerIdx (t : Tet) (w : Nat) : Nat :=
  if Nat.beq w t.v0 then 0
  else if Nat.beq w t.v1 then 1
  else if Nat.beq w t.v2 then 2
  else 3

/-- Helper: check `∀ i, idx ≤ i → i < idx + l.length → BTree.get none d tree i = l[i - idx]?`. -/
def checkEdgeTreeAux (d : Nat) (tree : BTree (Option DualEdge)) : Nat → List DualEdge → Bool
  | _, [] => true
  | idx, e :: rest =>
    (BTree.get none d tree idx == some e) && checkEdgeTreeAux d tree (idx + 1) rest

theorem checkEdgeTreeAux_sound (d : Nat) (tree : BTree (Option DualEdge)) :
    ∀ (l : List DualEdge) (idx i : Nat),
      checkEdgeTreeAux d tree idx l = true →
      idx ≤ i → i < idx + l.length →
      BTree.get none d tree i = l[i - idx]? := by
  intro l
  induction l with
  | nil =>
    intro idx i _ hle hlt
    simp at hlt
    omega
  | cons e rest ih =>
    intro idx i hchk hle hlt
    simp only [checkEdgeTreeAux, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hEq : i = idx
    · subst hEq
      simpa using hchk.1
    · have hgt : idx + 1 ≤ i := by omega
      have hlt' : i < (idx + 1) + rest.length := by simp at hlt; omega
      have hres := ih (idx + 1) i hchk.2 hgt hlt'
      have hidx : i - idx = (i - (idx + 1)) + 1 := by omega
      rw [hidx]
      simpa using hres

theorem checkEdgeTree_sound (d : Nat) (tree : BTree (Option DualEdge)) (es : List DualEdge)
    (hchk : checkEdgeTreeAux d tree 0 es = true) :
    ∀ eid, eid < es.length → BTree.get none d tree eid = es[eid]? := by
  intro eid hlt
  have h := checkEdgeTreeAux_sound d tree es 0 eid hchk (Nat.zero_le _) (by simpa using hlt)
  simpa using h

/-- Concrete BTree-backed representation of an `F3Cert` storing 4 corners per tetrahedron
for fast pure-kernel verification across Lean, `leanchecker`, `nanoda_bin`, and `con-ron`. -/
structure FastF3CertData where
  numVerts : Nat
  numTets : Nat
  B : Nat
  k : Nat
  hk : B < k
  edges : List DualEdge
  edgeDepth : Nat
  edgeTree : BTree (Option DualEdge)
  tetDepth : Nat
  tetTree : BTree Tet
  sTree : BTree Sign
  trefParentTree : BTree (Nat × Nat)
  trefDepthTree : BTree Nat
  markedList : List (Nat × Nat × Nat)
  qTree : BTree (Quad Sign)
  yTrees : List (BTree (Quad F3))
  pivList : List Nat

def FastF3CertData.toComplex (D : FastF3CertData) : DualComplex :=
  { numVerts := D.numVerts, numTets := D.numTets, edges := D.edges }

def FastF3CertData.getS (D : FastF3CertData) (eid : Nat) : Sign :=
  BTree.get Sign.pos D.edgeDepth D.sTree eid

def FastF3CertData.getQ (D : FastF3CertData) (w t : Nat) : Sign :=
  let c := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree t).cornerIdx w
  (BTree.get ⟨Sign.pos, Sign.pos, Sign.pos, Sign.pos⟩ D.tetDepth D.qTree t).pick c

def FastF3CertData.getY (D : FastF3CertData) (j : Nat) (w t : Nat) : F3 :=
  match D.yTrees[j]? with
  | none => F3.z0
  | some yt =>
    let c := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree t).cornerIdx w
    (BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt t).pick c

def FastF3CertData.getMarked (D : FastF3CertData) (a : Fin D.B) : Nat × Nat × Nat :=
  match D.markedList[a.val]? with
  | none => (0, 0, 0)
  | some m => m

def FastF3CertData.getPiv (D : FastF3CertData) (i : Fin D.k) : Nat :=
  match D.pivList[i.val]? with
  | none => 0
  | some p => p

def FastF3CertData.toF3Cert (D : FastF3CertData) : F3Cert D.toComplex where
  B := D.B
  k := D.k
  hk := D.hk
  s := D.getS
  trefParent := fun t => BTree.get (0, 0) D.tetDepth D.trefParentTree t
  trefDepth := fun t => BTree.get 0 D.tetDepth D.trefDepthTree t
  marked := D.getMarked
  q := D.getQ
  y := fun j w t => D.getY j.val w t
  piv := D.getPiv

def isMarkedInListB (ms : List (Nat × Nat × Nat)) (w eid : Nat) : Bool :=
  ms.any (fun m => Nat.beq m.1 w && Nat.beq m.2.2 eid)

/-- Check all `k` basis vectors on a single dual edge `e`, looking up `yt` ONCE per endpoint! -/
def checkYEdgeList (D : FastF3CertData) (eu ev : Nat) (se : Sign)
    (cuA cuB cuC cvA cvB cvC : Nat) : List (BTree (Quad F3)) → Bool
  | [] => true
  | yt :: rest =>
    let yu := BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt eu
    let yv := BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt ev
    let xa := F3.sub (yv.pick cvA) (F3.act se (yu.pick cuA))
    let xb := F3.sub (yv.pick cvB) (F3.act se (yu.pick cuB))
    let xc := F3.sub (yv.pick cvC) (F3.act se (yu.pick cuC))
    (xb == xa) && (xc == xa) && checkYEdgeList D eu ev se cuA cuB cuC cvA cvB cvC rest

theorem checkYEdgeList_sound (D : FastF3CertData) (eid : Nat) (e : DualEdge) :
    ∀ (yts : List (BTree (Quad F3))) (j : Nat) (yt : BTree (Quad F3)),
      yts[j]? = some yt →
      checkYEdgeList D e.u e.v (D.getS eid)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.b)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.c)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.b)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.c) yts = true →
      let yu := BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.u
      let yv := BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.v
      let xa := F3.sub (yv.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a))
                  (F3.act (D.getS eid) (yu.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a)))
      let xb := F3.sub (yv.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.b))
                  (F3.act (D.getS eid) (yu.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.b)))
      let xc := F3.sub (yv.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.c))
                  (F3.act (D.getS eid) (yu.pick ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.c)))
      xb = xa ∧ xc = xa := by
  intro yts
  induction yts with
  | nil =>
    intro j yt hj _
    simp at hj
  | cons y0 rest ih =>
    intro j yt hj hchk
    simp only [checkYEdgeList, Bool.and_eq_true, beq_iff_eq] at hchk
    cases j with
    | zero =>
      simp at hj
      subst hj
      exact ⟨hchk.1.1, hchk.1.2⟩
    | succ j' =>
      simp at hj
      exact ih j' yt hj hchk.2

/-- Single linear pass over `D.edges` checking `edgeBounds`, `qValid`, and `yConsistent`. -/
def checkAllEdges (D : FastF3CertData) : Nat → List DualEdge → Bool
  | _, [] => true
  | eid, e :: rest =>
    let boundsOk := Nat.blt e.u D.numTets && Nat.blt e.v D.numTets
    let se := D.getS eid
    let tu := BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u
    let tv := BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v
    let cuA := tu.cornerIdx e.a
    let cuB := tu.cornerIdx e.b
    let cuC := tu.cornerIdx e.c
    let cvA := tv.cornerIdx e.a
    let cvB := tv.cornerIdx e.b
    let cvC := tv.cornerIdx e.c
    let qu := BTree.get ⟨Sign.pos, Sign.pos, Sign.pos, Sign.pos⟩ D.tetDepth D.qTree e.u
    let qv := BTree.get ⟨Sign.pos, Sign.pos, Sign.pos, Sign.pos⟩ D.tetDepth D.qTree e.v
    let qA := isMarkedInListB D.markedList e.a eid || (qv.pick cvA == Sign.mul (qu.pick cuA) se)
    let qB := isMarkedInListB D.markedList e.b eid || (qv.pick cvB == Sign.mul (qu.pick cuB) se)
    let qC := isMarkedInListB D.markedList e.c eid || (qv.pick cvC == Sign.mul (qu.pick cuC) se)
    let yOk := checkYEdgeList D e.u e.v se cuA cuB cuC cvA cvB cvC D.yTrees
    boundsOk && qA && qB && qC && yOk && checkAllEdges D (eid + 1) rest

/-- Check `trefValid` and `trefNorm` for all `t ∈ {1, ..., numTets - 1}`. -/
def checkTrefFrom (D : FastF3CertData) (numEdges : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | t, fuel + 1 =>
    let pe := BTree.get (0, 0) D.tetDepth D.trefParentTree t
    let p := pe.1
    let eid := pe.2
    let edgeOk :=
      if Nat.blt eid numEdges then
        match BTree.get none D.edgeDepth D.edgeTree eid with
        | none => false
        | some e =>
          let dp := BTree.get 0 D.tetDepth D.trefDepthTree p
          let dt := BTree.get 0 D.tetDepth D.trefDepthTree t
          let endsOk := (Nat.beq e.u p && Nat.beq e.v t) || (Nat.beq e.u t && Nat.beq e.v p)
          let se := D.getS eid
          let cuA := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a
          let cvA := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a
          let normOk := D.yTrees.all (fun yt =>
            let yu := (BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.u).pick cuA
            let yv := (BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.v).pick cvA
            F3.sub yv (F3.act se yu) == F3.z0)
          Nat.blt p D.numTets && Nat.blt dp dt && endsOk && normOk
      else
        false
    edgeOk && checkTrefFrom D numEdges (t + 1) fuel

/-- Check `markedValid` for all `a < B`. -/
def checkMarkedList (D : FastF3CertData) (numEdges : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | m :: rest =>
    let mv := m.1
    let mT := m.2.1
    let me := m.2.2
    let ok :=
      if Nat.blt me numEdges then
        match BTree.get none D.edgeDepth D.edgeTree me with
        | none => false
        | some e => e.containsB mv && (Nat.beq mT e.u || Nat.beq mT e.v)
      else
        false
    ok && checkMarkedList D numEdges rest

/-- Check `pivValid` and `pivId` for all `i, j < k`. -/
def checkPivRow (D : FastF3CertData) (i eid : Nat) (e : DualEdge) (cuA cvA : Nat) :
    Nat → List (BTree (Quad F3)) → Bool
  | _, [] => true
  | j, yt :: rest =>
    let yu := (BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.u).pick cuA
    let yv := (BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.v).pick cvA
    let val := F3.sub yv (F3.act (D.getS eid) yu)
    let expected := if Nat.beq i j then F3.z1 else F3.z0
    (val == expected) && checkPivRow D i eid e cuA cvA (j + 1) rest

def checkPivList (D : FastF3CertData) (numEdges : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, eid :: rest =>
    let ok :=
      if Nat.blt eid numEdges then
        match BTree.get none D.edgeDepth D.edgeTree eid with
        | none => false
        | some e =>
          let cuA := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a
          let cvA := (BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a
          checkPivRow D i eid e cuA cvA 0 D.yTrees
      else
        false
    ok && checkPivList D numEdges (i + 1) rest

/-- Master fast boolean certificate checker. -/
def checkFastF3Cert (D : FastF3CertData) : Bool :=
  let numEdges := D.edges.length
  Nat.beq D.markedList.length D.B &&
  Nat.beq D.yTrees.length D.k &&
  Nat.beq D.pivList.length D.k &&
  checkEdgeTreeAux D.edgeDepth D.edgeTree 0 D.edges &&
  checkAllEdges D 0 D.edges &&
  checkTrefFrom D numEdges 1 (D.numTets - 1) &&
  checkMarkedList D numEdges D.markedList &&
  checkPivList D numEdges 0 D.pivList

/-! ### Soundness Proof: `checkFastF3Cert D = true → ValidF3Cert D.toComplex D.toF3Cert` -/

theorem checkAllEdges_sound (D : FastF3CertData) (hMLen : D.markedList.length = D.B) :
    ∀ (l : List DualEdge) (base : Nat),
      checkAllEdges D base l = true →
      ∀ (eid : Nat) (e : DualEdge),
        base ≤ eid → l[eid - base]? = some e → D.edges[eid]? = some e →
        (e.u < D.numTets ∧ e.v < D.numTets) ∧
        (∀ w, e.contains w → ¬ D.toF3Cert.isMarkedAt w eid →
          D.toF3Cert.q w e.v = Sign.mul (D.toF3Cert.q w e.u) (D.toF3Cert.s eid)) ∧
        (∀ (j : Fin D.k) (w : Nat), e.contains w →
          F3.sub (D.toF3Cert.y j w e.v) (F3.act (D.toF3Cert.s eid) (D.toF3Cert.y j w e.u)) =
          D.toF3Cert.cocycle j eid) := by
  intro l
  induction l with
  | nil =>
    intro base _ eid e _ hget _
    simp at hget
  | cons e0 rest ih =>
    intro base hchk eid e hle hget hE
    simp only [checkAllEdges, Bool.and_eq_true] at hchk
    by_cases hEq : eid = base
    · subst hEq
      simp at hget
      cases hget
      have hBnd : e0.u < D.numTets ∧ e0.v < D.numTets := by
        have h1 := hchk.1.1.1.1.1
        simp [Nat.blt_eq] at h1
        exact h1
      have hQA := hchk.1.1.1.1.2
      have hQB := hchk.1.1.1.2
      have hQC := hchk.1.1.2
      have hY := hchk.1.2
      refine ⟨hBnd, ?_, ?_⟩
      · intro w hw hNotM
        have hQBranch : ∀ (hOr : (isMarkedInListB D.markedList w eid ||
            (D.getQ w e0.v == Sign.mul (D.getQ w e0.u) (D.getS eid))) = true),
            D.toF3Cert.q w e0.v = Sign.mul (D.toF3Cert.q w e0.u) (D.toF3Cert.s eid) := by
          intro hOr
          cases hm : isMarkedInListB D.markedList w eid with
          | true =>
            unfold isMarkedInListB at hm
            rcases List.any_eq_true.mp hm with ⟨m, hmem, hmPred⟩
            simp [Bool.and_eq_true, Nat.beq_eq] at hmPred
            rcases List.getElem_of_mem hmem with ⟨idx, hidx, hmEq⟩
            have hidxB : idx < D.B := by rw [← hMLen]; exact hidx
            let a : Fin D.B := ⟨idx, hidxB⟩
            have haGet : D.markedList[a.val]? = some m := by
              rw [List.getElem?_eq_some_iff.mpr ⟨hidx, rfl⟩, hmEq]
            have haM : D.toF3Cert.marked a = m := by
              simp [FastF3CertData.toF3Cert, FastF3CertData.getMarked, haGet]
            exact False.elim (hNotM ⟨a, by rw [haM]; exact hmPred.1, by rw [haM]; exact hmPred.2⟩)
          | false =>
            rw [hm, Bool.false_or, beq_iff_eq] at hOr
            exact hOr
        rcases hw with rfl | rfl | rfl
        · exact hQBranch hQA
        · exact hQBranch hQB
        · exact hQBranch hQC
      · intro j w hw
        have hCoc : D.toF3Cert.cocycle j eid =
            F3.sub (D.getY j.val e0.a e0.v) (F3.act (D.getS eid) (D.getY j.val e0.a e0.u)) := by
          unfold F3Cert.cocycle FastF3CertData.toF3Cert FastF3CertData.toComplex
          simp [hE]
        rw [hCoc]
        cases hyt : D.yTrees[j.val]? with
        | none =>
          simp [FastF3CertData.toF3Cert, FastF3CertData.getY, hyt, F3.act_zero, F3.sub_self]
        | some yt =>
          have hySound := checkYEdgeList_sound D eid e0 D.yTrees j.val yt hyt hY
          simp only [FastF3CertData.toF3Cert, FastF3CertData.getY, hyt]
          rcases hw with rfl | rfl | rfl
          · rfl
          · exact hySound.1
          · exact hySound.2
    · have hgt : base + 1 ≤ eid := by omega
      have hsub : eid - base = (eid - (base + 1)) + 1 := by omega
      rw [hsub] at hget
      exact ih (base + 1) hchk.2 eid e hgt (by simpa only [List.getElem?_cons_succ] using hget) hE

theorem checkTrefFrom_sound (D : FastF3CertData)
    (hETree : ∀ eid, eid < D.edges.length → BTree.get none D.edgeDepth D.edgeTree eid = D.edges[eid]?) :
    ∀ (fuel base t : Nat),
      checkTrefFrom D D.edges.length base fuel = true →
      base ≤ t → t < base + fuel →
      (let p := (D.toF3Cert.trefParent t).1
       let eid := (D.toF3Cert.trefParent t).2
       ∃ e, D.edges[eid]? = some e ∧
         p < D.numTets ∧
         D.toF3Cert.trefDepth p < D.toF3Cert.trefDepth t ∧
         ((e.u = p ∧ e.v = t) ∨ (e.u = t ∧ e.v = p))) ∧
      (∀ j : Fin D.k, D.toF3Cert.cocycle j (D.toF3Cert.trefParent t).2 = F3.z0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro base t _ hle hlt
    omega
  | succ f ih =>
    intro base t hchk hle hlt
    simp only [checkTrefFrom, Bool.and_eq_true] at hchk
    by_cases hEq : t = base
    · subst hEq
      have h1 := hchk.1
      generalize hpe : BTree.get (0, 0) D.tetDepth D.trefParentTree t = pe at h1
      by_cases heidLt : pe.2 < D.edges.length
      · have hblt : Nat.blt pe.2 D.edges.length = true := Nat.blt_eq.mpr heidLt
        simp only [hblt, ↓reduceIte] at h1
        rw [hETree pe.2 heidLt] at h1
        cases hE : D.edges[pe.2]? with
        | none => rw [hE] at h1; cases h1
        | some e =>
          rw [hE] at h1
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
          have hpEq : D.toF3Cert.trefParent t = pe := hpe
          refine ⟨?_, ?_⟩
          · refine ⟨e, ?_, ?_, ?_, ?_⟩
            · rw [hpEq]; exact hE
            · rw [hpEq]; exact h1.1.1.1
            · rw [hpEq]; exact h1.1.1.2
            · rw [hpEq]; exact h1.1.2
          · intro j
            rw [hpEq]
            unfold F3Cert.cocycle FastF3CertData.toF3Cert FastF3CertData.toComplex
            simp only [hE]
            cases hyt : D.yTrees[j.val]? with
            | none => simp [FastF3CertData.getY, hyt, F3.act_zero, F3.sub_self]
            | some yt =>
              have hmem : yt ∈ D.yTrees := List.mem_of_getElem? hyt
              have hall := List.all_eq_true.mp h1.2 yt hmem
              simp only [beq_iff_eq] at hall
              simpa [FastF3CertData.getY, hyt] using hall
      · have hblt : Nat.blt pe.2 D.edges.length = false := by
          cases h : Nat.blt pe.2 D.edges.length with
          | false => rfl
          | true => exact False.elim (heidLt (Nat.blt_eq.mp h))
        simp [hblt] at h1
    · exact ih (base + 1) t hchk.2 (by omega) (by omega)

theorem checkMarkedList_sound (D : FastF3CertData)
    (hETree : ∀ eid, eid < D.edges.length → BTree.get none D.edgeDepth D.edgeTree eid = D.edges[eid]?) :
    ∀ (ms : List (Nat × Nat × Nat)) (idx : Nat) (m : Nat × Nat × Nat),
      checkMarkedList D D.edges.length ms = true →
      ms[idx]? = some m →
      ∃ e, D.edges[m.2.2]? = some e ∧ e.contains m.1 ∧ (m.2.1 = e.u ∨ m.2.1 = e.v) := by
  intro ms
  induction ms with
  | nil =>
    intro idx m _ hget
    simp at hget
  | cons m0 rest ih =>
    intro idx m hchk hget
    simp only [checkMarkedList, Bool.and_eq_true] at hchk
    cases idx with
    | zero =>
      simp at hget
      cases hget
      have h1 := hchk.1
      by_cases hlt : m0.2.2 < D.edges.length
      · have hblt : Nat.blt m0.2.2 D.edges.length = true := Nat.blt_eq.mpr hlt
        simp only [hblt, ↓reduceIte] at h1
        rw [hETree m0.2.2 hlt] at h1
        cases hE : D.edges[m0.2.2]? with
        | none => rw [hE] at h1; cases h1
        | some e =>
          rw [hE] at h1
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
          exact ⟨e, rfl, (e.containsB_iff m0.1).mp h1.1, h1.2⟩
      · have hblt : Nat.blt m0.2.2 D.edges.length = false := by
          cases h : Nat.blt m0.2.2 D.edges.length with
          | false => rfl
          | true => exact False.elim (hlt (Nat.blt_eq.mp h))
        simp [hblt] at h1
    | succ idx' =>
      simp at hget
      exact ih idx' m hchk.2 hget

theorem checkPivRow_sound (D : FastF3CertData) (i eid : Nat) (e : DualEdge) :
    ∀ (yts : List (BTree (Quad F3))) (base j : Nat) (yt : BTree (Quad F3)),
      checkPivRow D i eid e
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a)
        ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a) base yts = true →
      base ≤ j → yts[j - base]? = some yt →
      F3.sub ((BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.v).pick
                ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.v).cornerIdx e.a))
             (F3.act (D.getS eid)
               ((BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ D.tetDepth yt e.u).pick
                ((BTree.get ⟨0, 0, 0, 0⟩ D.tetDepth D.tetTree e.u).cornerIdx e.a))) =
      if i = j then F3.z1 else F3.z0 := by
  intro yts
  induction yts with
  | nil =>
    intro base j yt _ _ hget
    simp at hget
  | cons y0 rest ih =>
    intro base j yt hchk hle hget
    simp only [checkPivRow, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hEq : j = base
    · subst hEq
      simp at hget
      cases hget
      by_cases hij : i = j
      · subst hij
        have hbeq : Nat.beq i i = true := Nat.beq_eq.mpr rfl
        simpa [hbeq] using hchk.1
      · have hbeq : Nat.beq i j = false := by
          cases h : Nat.beq i j with
          | false => rfl
          | true => exact False.elim (hij (Nat.beq_eq.mp h))
        simpa [hij, hbeq] using hchk.1
    · have hgt : base + 1 ≤ j := by omega
      have hsub : j - base = (j - (base + 1)) + 1 := by omega
      rw [hsub] at hget
      exact ih (base + 1) j yt hchk.2 hgt (by simpa only [List.getElem?_cons_succ] using hget)

theorem checkPivList_sound (D : FastF3CertData) (hYLen : D.yTrees.length = D.k)
    (hETree : ∀ eid, eid < D.edges.length → BTree.get none D.edgeDepth D.edgeTree eid = D.edges[eid]?) :
    ∀ (ps : List Nat) (base i : Nat) (eid : Nat),
      checkPivList D D.edges.length base ps = true →
      base ≤ i → ps[i - base]? = some eid →
      eid < D.edges.length ∧
      ∀ j : Fin D.k,
        D.toF3Cert.cocycle j eid = if i = j.val then F3.z1 else F3.z0 := by
  intro ps
  induction ps with
  | nil =>
    intro base i eid _ _ hget
    simp at hget
  | cons p0 rest ih =>
    intro base i eid hchk hle hget
    simp only [checkPivList, Bool.and_eq_true] at hchk
    by_cases hEq : i = base
    · subst hEq
      simp at hget
      cases hget
      have h1 := hchk.1
      by_cases hlt : p0 < D.edges.length
      · have hblt : Nat.blt p0 D.edges.length = true := Nat.blt_eq.mpr hlt
        simp only [hblt, ↓reduceIte] at h1
        rw [hETree p0 hlt] at h1
        cases hE : D.edges[p0]? with
        | none => rw [hE] at h1; cases h1
        | some e =>
          rw [hE] at h1
          refine ⟨hlt, ?_⟩
          intro j
          have hjLt : j.val < D.yTrees.length := by rw [hYLen]; exact j.isLt
          have hyt : D.yTrees[j.val]? = some D.yTrees[j.val] :=
            List.getElem?_eq_some_iff.mpr ⟨hjLt, rfl⟩
          have hrow := checkPivRow_sound D i p0 e D.yTrees 0 j.val D.yTrees[j.val] h1 (Nat.zero_le _) (by simp [hyt])
          unfold F3Cert.cocycle FastF3CertData.toF3Cert FastF3CertData.toComplex
          simp only [hE, FastF3CertData.getY, hyt]
          exact hrow
      · have hblt : Nat.blt p0 D.edges.length = false := by
          cases h : Nat.blt p0 D.edges.length with
          | false => rfl
          | true => exact False.elim (hlt (Nat.blt_eq.mp h))
        simp [hblt] at h1
    · have hgt : base + 1 ≤ i := by omega
      have hsub : i - base = (i - (base + 1)) + 1 := by omega
      rw [hsub] at hget
      exact ih (base + 1) i eid hchk.2 hgt (by simpa only [List.getElem?_cons_succ] using hget)

theorem checkFastF3Cert_sound (D : FastF3CertData) (hchk : checkFastF3Cert D = true) :
    ValidF3Cert D.toComplex D.toF3Cert := by
  unfold checkFastF3Cert at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  have hMLen : D.markedList.length = D.B := hchk.1.1.1.1.1.1.1
  have hYLen : D.yTrees.length = D.k := hchk.1.1.1.1.1.1.2
  have hPLen : D.pivList.length = D.k := hchk.1.1.1.1.1.2
  have hETreeChk := hchk.1.1.1.1.2
  have hEdgesChk := hchk.1.1.1.2
  have hTrefChk := hchk.1.1.2
  have hMarkChk := hchk.1.2
  have hPivChk := hchk.2
  have hETree : ∀ eid, eid < D.edges.length → BTree.get none D.edgeDepth D.edgeTree eid = D.edges[eid]? :=
    checkEdgeTree_sound D.edgeDepth D.edgeTree D.edges hETreeChk
  have hAllE := checkAllEdges_sound D hMLen D.edges 0 hEdgesChk
  refine
    { edgeBounds := ?_
      trefValid := ?_
      markedValid := ?_
      qValid := ?_
      yConsistent := ?_
      trefNorm := ?_
      pivValid := ?_
      pivId := ?_ }
  · intro eid e hE
    dsimp [FastF3CertData.toComplex] at hE ⊢
    exact (hAllE eid e (Nat.zero_le _) (by simpa using hE) hE).1
  · intro t htPos htLt
    dsimp [FastF3CertData.toComplex] at htLt ⊢
    exact (checkTrefFrom_sound D hETree (D.numTets - 1) 1 t hTrefChk htPos (by omega)).1
  · intro a
    have haLt : a.val < D.markedList.length := by rw [hMLen]; exact a.isLt
    have hget : D.markedList[a.val]? = some D.markedList[a.val] :=
      List.getElem?_eq_some_iff.mpr ⟨haLt, rfl⟩
    have hmEq : D.toF3Cert.marked a = D.markedList[a.val] := by
      simp [FastF3CertData.toF3Cert, FastF3CertData.getMarked, hget]
    rw [hmEq]
    exact checkMarkedList_sound D hETree D.markedList a.val D.markedList[a.val] hMarkChk hget
  · intro eid e hE w hw hNotM
    dsimp [FastF3CertData.toComplex] at hE ⊢
    exact (hAllE eid e (Nat.zero_le _) (by simpa using hE) hE).2.1 w hw hNotM
  · intro j eid e hE w hw
    dsimp [FastF3CertData.toComplex] at hE ⊢
    exact (hAllE eid e (Nat.zero_le _) (by simpa using hE) hE).2.2 j w hw
  · intro j t htPos htLt
    dsimp [FastF3CertData.toComplex] at htLt ⊢
    exact (checkTrefFrom_sound D hETree (D.numTets - 1) 1 t hTrefChk htPos (by omega)).2 j
  · intro i
    have hiLt : i.val < D.pivList.length := by rw [hPLen]; exact i.isLt
    have hget : D.pivList[i.val]? = some D.pivList[i.val] :=
      List.getElem?_eq_some_iff.mpr ⟨hiLt, rfl⟩
    have hpEq : D.toF3Cert.piv i = D.pivList[i.val] := by
      simp [FastF3CertData.toF3Cert, FastF3CertData.getPiv, hget]
    rw [hpEq]
    exact (checkPivList_sound D hYLen hETree D.pivList 0 i.val D.pivList[i.val] hPivChk (Nat.zero_le _) (by simp [hget])).1
  · intro i j
    have hiLt : i.val < D.pivList.length := by rw [hPLen]; exact i.isLt
    have hget : D.pivList[i.val]? = some D.pivList[i.val] :=
      List.getElem?_eq_some_iff.mpr ⟨hiLt, rfl⟩
    have hpEq : D.toF3Cert.piv i = D.pivList[i.val] := by
      simp [FastF3CertData.toF3Cert, FastF3CertData.getPiv, hget]
    rw [hpEq]
    have hres := (checkPivList_sound D hYLen hETree D.pivList 0 i.val D.pivList[i.val] hPivChk (Nat.zero_le _) (by simp [hget])).2 j
    by_cases hij : i = j
    · subst hij
      simpa using hres
    · have hvalNe : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simpa [hij, hvalNe] using hres

theorem not_is2LC_of_fastCert (D : FastF3CertData)
    (hPos : 0 < D.numTets) (hchk : checkFastF3Cert D = true) :
    ¬ Is2LC D.toComplex :=
  not_is2LC_of_f3_certificate D.toComplex D.toF3Cert (checkFastF3Cert_sound D hchk) hPos

end Non2LC3SphereCert
