/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.GreedyClosure
import Non2LC3SphereCert.PachnerPL3Sphere

namespace Non2LC3SphereCert

/-! ### General Rooted-Tree Acyclicity & Explicit Legal-Schedule Soundness -/

/-- A rooted parent-depth tree specification on `C` certifies `IsSpanningTree C T`. -/
structure RootedTreeCert (C : DualComplex) (T : Nat → Prop) where
  parent : Nat → Nat × Nat
  depth : Nat → Nat
  valid : ∀ eid, T eid → eid < C.edges.length
  rootDepth : depth 0 = 0
  parentValid : ∀ t, 0 < t → t < C.numTets →
    let p := (parent t).1
    let eid := (parent t).2
    T eid ∧ p < C.numTets ∧ depth p < depth t ∧
    ∃ e, C.edges[eid]? = some e ∧ ((e.u = p ∧ e.v = t) ∨ (e.u = t ∧ e.v = p))
  uniqueParentEdge : ∀ (eid : Nat) (e : DualEdge), T eid → C.edges[eid]? = some e →
    (depth e.u < depth e.v ∧ (parent e.v).2 = eid ∧ (parent e.v).1 = e.u) ∨
    (depth e.v < depth e.u ∧ (parent e.u).2 = eid ∧ (parent e.u).1 = e.v)

theorem RootedTreeCert.connected {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T) :
    ∀ t, t < C.numTets → ∃ w, WalkIn C T w 0 t := by
  have hGen : ∀ d t, t < C.numTets → R.depth t ≤ d → ∃ w, WalkIn C T w 0 t := by
    intro d
    induction d with
    | zero =>
      intro t ht hdep
      cases t with
      | zero => exact ⟨[], WalkIn.nil 0⟩
      | succ t' =>
        rcases R.parentValid (t' + 1) (Nat.succ_pos _) ht with ⟨_, _, hlt, _⟩
        omega
    | succ k ih =>
      intro t ht hdep
      cases t with
      | zero => exact ⟨[], WalkIn.nil 0⟩
      | succ t' =>
        rcases R.parentValid (t' + 1) (Nat.succ_pos _) ht with ⟨hT, hpLt, hpDep, e, hE, hEnds⟩
        rcases ih (R.parent (t' + 1)).1 hpLt (by omega) with ⟨wp, hwp⟩
        cases hEnds with
        | inl h1 =>
          have hstep : WalkIn C T [((R.parent (t' + 1)).2, true)] (R.parent (t' + 1)).1 (t' + 1) :=
            WalkIn.cons hT hE h1.1.symm (by simp [DualEdge.dst, h1.2]; exact WalkIn.nil _)
          exact ⟨wp ++ [((R.parent (t' + 1)).2, true)], hwp.append hstep⟩
        | inr h2 =>
          have hstep : WalkIn C T [((R.parent (t' + 1)).2, false)] (R.parent (t' + 1)).1 (t' + 1) :=
            WalkIn.cons hT hE (by simp [DualEdge.src, h2.2])
              (by simp [DualEdge.dst, h2.1]; exact WalkIn.nil _)
          exact ⟨wp ++ [((R.parent (t' + 1)).2, false)], hwp.append hstep⟩
  exact fun t ht => hGen (R.depth t) t ht (Nat.le_refl _)

theorem RootedTreeCert.up_step_parent {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T)
    {eid : Nat} {dir : Bool} {e : DualEdge} (hT : T eid) (hE : C.edges[eid]? = some e)
    (hUp : R.depth (e.src dir) < R.depth (e.dst dir)) :
    (R.parent (e.dst dir)).2 = eid ∧ (R.parent (e.dst dir)).1 = e.src dir := by
  rcases R.uniqueParentEdge eid e hT hE with ⟨huv, hpE, hpV⟩ | ⟨hvu, hpE, hpV⟩
  · cases dir
    · simp [DualEdge.src, DualEdge.dst] at hUp; omega
    · simp [DualEdge.src, DualEdge.dst]; exact ⟨hpE, hpV⟩
  · cases dir
    · simp [DualEdge.src, DualEdge.dst]; exact ⟨hpE, hpV⟩
    · simp [DualEdge.src, DualEdge.dst] at hUp; omega

theorem RootedTreeCert.down_step_parent {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T)
    {eid : Nat} {dir : Bool} {e : DualEdge} (hT : T eid) (hE : C.edges[eid]? = some e)
    (hDn : R.depth (e.dst dir) < R.depth (e.src dir)) :
    (R.parent (e.src dir)).2 = eid ∧ (R.parent (e.src dir)).1 = e.dst dir := by
  have hUp : R.depth (e.src (!dir)) < R.depth (e.dst (!dir)) := by
    rw [e.src_not, e.dst_not]; exact hDn
  have h := R.up_step_parent hT hE hUp
  rw [e.src_not, e.dst_not] at h
  exact h

theorem RootedTreeCert.up_stays_up {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T)
    {eid : Nat} {dir : Bool} {e : DualEdge} {rest : List (Nat × Bool)} {t₁ t₂ : Nat}
    (hWalk : WalkIn C T ((eid, dir) :: rest) t₁ t₂)
    (hNB : NonBacktracking ((eid, dir) :: rest))
    (hE : C.edges[eid]? = some e)
    (hUp : R.depth (e.src dir) < R.depth (e.dst dir)) :
    R.depth t₁ < R.depth t₂ := by
  induction rest generalizing eid dir e t₁ with
  | nil =>
    cases hWalk with
    | @cons _ _ e' _ _ _ _ hE' hSrc hRest =>
      cases hRest
      have heq : e' = e := Option.some.inj (hE'.symm.trans hE)
      subst heq
      rw [hSrc]
      exact hUp
  | cons p₂ rest₂ ih =>
    cases hWalk with
    | @cons _ _ e' _ _ _ hT₁ hE' hSrc hRest =>
      have heq : e' = e := Option.some.inj (hE'.symm.trans hE)
      subst heq
      cases hRest with
      | @cons eid₂ dir₂ e₂ _ _ _ hT₂ hE₂ hSrc₂ hRest₂ =>
        rcases hNB with ⟨hNoBack, hNB₂⟩
        have hUp₁ := R.up_step_parent hT₁ hE hUp
        have hUp₂ : R.depth (e₂.src dir₂) < R.depth (e₂.dst dir₂) := by
          rcases R.uniqueParentEdge eid₂ e₂ hT₂ hE₂ with ⟨huv, _, _⟩ | ⟨hvu, _, _⟩
          · cases dir₂
            · exfalso
              have hDn₂ : R.depth (e₂.dst false) < R.depth (e₂.src false) := by
                simpa [DualEdge.src, DualEdge.dst] using huv
              have hP₂ := R.down_step_parent hT₂ hE₂ hDn₂
              rw [← hSrc₂] at hP₂
              have heidEq : eid = eid₂ := hUp₁.1.symm.trans hP₂.1
              subst heidEq
              have heEq : e₂ = e' := Option.some.inj (hE₂.symm.trans hE)
              subst heEq
              cases dir
              · simp [DualEdge.src, DualEdge.dst] at hUp; omega
              · exact hNoBack ⟨rfl, rfl⟩
            · simpa [DualEdge.src, DualEdge.dst] using huv
          · cases dir₂
            · simpa [DualEdge.src, DualEdge.dst] using hvu
            · exfalso
              have hDn₂ : R.depth (e₂.dst true) < R.depth (e₂.src true) := by
                simpa [DualEdge.src, DualEdge.dst] using hvu
              have hP₂ := R.down_step_parent hT₂ hE₂ hDn₂
              rw [← hSrc₂] at hP₂
              have heidEq : eid = eid₂ := hUp₁.1.symm.trans hP₂.1
              subst heidEq
              have heEq : e₂ = e' := Option.some.inj (hE₂.symm.trans hE)
              subst heEq
              cases dir
              · exact hNoBack ⟨rfl, rfl⟩
              · simp [DualEdge.src, DualEdge.dst] at hUp; omega
        have hRec := ih (WalkIn.cons hT₂ hE₂ hSrc₂ hRest₂) hNB₂ hE₂ hUp₂
        rw [hSrc]
        exact Nat.lt_trans hUp hRec

theorem nonBacktracking_append_left {w₁ w₂ : List (Nat × Bool)}
    (h : NonBacktracking (w₁ ++ w₂)) : NonBacktracking w₁ := by
  induction w₁ with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      exact ⟨h.1, ih h.2⟩

theorem nonBacktracking_reverse : ∀ (w : List (Nat × Bool)),
    NonBacktracking w → NonBacktracking (revWalk w) := by
  intro w
  induction w with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro hNB
    cases rest with
    | nil => trivial
    | cons b bs =>
      rcases hNB with ⟨hNoBack, hRest⟩
      have ih' := ih hRest
      have hPair : NonBacktracking [(b.1, !b.2), (a.1, !a.2)] := by
        refine ⟨?_, trivial⟩
        intro ⟨hEq, hDir⟩
        apply hNoBack
        refine ⟨hEq.symm, ?_⟩
        cases a.2 <;> cases b.2 <;> simp_all
      have hGlue : ∀ (l : List (Nat × Bool)) (x y : Nat × Bool),
          NonBacktracking (l ++ [x]) → ¬ (x.1 = y.1 ∧ x.2 = !y.2) →
          NonBacktracking (l ++ [x, y]) := by
        intro l x y
        induction l with
        | nil => intro _ hxy; exact ⟨hxy, trivial⟩
        | cons u us ihL =>
          intro hl hxy
          cases us with
          | nil => exact ⟨hl.1, ⟨hxy, trivial⟩⟩
          | cons v vs => exact ⟨hl.1, ihL hl.2 hxy⟩
      simp only [revWalk, List.map_cons, List.reverse_cons] at ih' ⊢
      have hEqApp : ((bs.map fun p => (p.1, !p.2)).reverse ++ [(b.1, !b.2)]) ++ [(a.1, !a.2)] =
          (bs.map fun p => (p.1, !p.2)).reverse ++ [(b.1, !b.2), (a.1, !a.2)] := by
        simp [List.append_assoc]
      rw [hEqApp]
      exact hGlue _ _ _ ih' hPair.1

theorem WalkIn.split_last {C : DualComplex} {T : Nat → Prop} {w : List (Nat × Bool)} {p : Nat × Bool} {t₁ t₂ : Nat}
    (h : WalkIn C T (w ++ [p]) t₁ t₂) :
    ∃ (e : DualEdge), T p.1 ∧ C.edges[p.1]? = some e ∧ t₂ = e.dst p.2 ∧ WalkIn C T w t₁ (e.src p.2) := by
  induction w generalizing t₁ with
  | nil =>
    cases h with
    | @cons _ _ e _ _ _ hT hE hSrc hRest =>
      cases hRest
      exact ⟨e, hT, hE, rfl, by rw [hSrc]; exact WalkIn.nil _⟩
  | cons q qs ih =>
    cases h with
    | @cons _ _ eq _ _ _ hTq hEq hSrcq hRest =>
      rcases ih hRest with ⟨e, hT, hE, hDst, hW⟩
      exact ⟨e, hT, hE, hDst, WalkIn.cons hTq hEq hSrcq hW⟩

theorem list_split_last {α : Type} (x : α) (xs : List α) :
    ∃ (mid : List α) (last : α), x :: xs = mid ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih =>
    rcases ih y with ⟨mid, last, h⟩
    exact ⟨x :: mid, last, by simp [h]⟩

theorem RootedTreeCert.acyclic {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T) :
    IsAcyclic C T := by
  have hMain : ∀ (n : Nat) (w : List (Nat × Bool)) (t : Nat),
      w.length ≤ n → w ≠ [] → NonBacktracking w → ¬ WalkIn C T w t t := by
    intro n
    induction n with
    | zero =>
      intro w _ hlen hne _ _
      cases w with
      | nil => exact hne rfl
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro w t hlen hne hNB hWalk
      cases w with
      | nil => exact hne rfl
      | cons p₁ rest =>
        cases hWalk with
        | @cons eid₁ d₁ e₁ _ _ _ hT₁ hE₁ hSrc₁ hRest₁ =>
          have hNotUp₁ : ¬ (R.depth (e₁.src d₁) < R.depth (e₁.dst d₁)) := by
            intro hUp₁
            have hLt := R.up_stays_up (WalkIn.cons hT₁ hE₁ hSrc₁ hRest₁) hNB hE₁ hUp₁
            omega
          have hDn₁ : R.depth (e₁.dst d₁) < R.depth (e₁.src d₁) := by
            rcases R.uniqueParentEdge eid₁ e₁ hT₁ hE₁ with ⟨huv, _, _⟩ | ⟨hvu, _, _⟩
            · cases d₁ <;> simp [DualEdge.src, DualEdge.dst] at hNotUp₁ ⊢ <;> omega
            · cases d₁ <;> simp [DualEdge.src, DualEdge.dst] at hNotUp₁ ⊢ <;> omega
          have hP₁ := R.down_step_parent hT₁ hE₁ hDn₁
          cases rest with
          | nil =>
            cases hRest₁
            rw [hSrc₁] at hDn₁
            omega
          | cons q qs =>
            rcases list_split_last q qs with ⟨mid, ⟨pEid, pDir⟩, hEqRest⟩
            let pLast : Nat × Bool := (pEid, pDir)
            rw [hEqRest] at hRest₁ hNB hlen
            rcases WalkIn.split_last hRest₁ with ⟨eL, hTL, hEL, hDstL, hMid⟩
            have hRevWalk : WalkIn C T (revWalk ((eid₁, d₁) :: (mid ++ [pLast]))) t t :=
              (WalkIn.cons hT₁ hE₁ hSrc₁ hRest₁).reverse
            have hRevNB : NonBacktracking (revWalk ((eid₁, d₁) :: (mid ++ [pLast]))) :=
              nonBacktracking_reverse _ hNB
            have hRevHead : revWalk ((eid₁, d₁) :: (mid ++ [pLast])) =
                (pLast.1, !pLast.2) :: (revWalk mid ++ [(eid₁, !d₁)]) := by
              simp [revWalk, List.map_append, List.reverse_append]
            rw [hRevHead] at hRevWalk hRevNB
            have hNotDnL : ¬ (R.depth (eL.dst pLast.2) < R.depth (eL.src pLast.2)) := by
              intro hDnL
              have hUpRev : R.depth (eL.src (!pLast.2)) < R.depth (eL.dst (!pLast.2)) := by
                rw [eL.src_not, eL.dst_not]; exact hDnL
              have hLt := R.up_stays_up hRevWalk hRevNB hEL hUpRev
              omega
            have hUpL : R.depth (eL.src pLast.2) < R.depth (eL.dst pLast.2) := by
              rcases R.uniqueParentEdge pLast.1 eL hTL hEL with ⟨huv, _, _⟩ | ⟨hvu, _, _⟩
              · cases pDir <;> simp [pLast, DualEdge.src, DualEdge.dst] at hNotDnL ⊢ <;> omega
              · cases pDir <;> simp [pLast, DualEdge.src, DualEdge.dst] at hNotDnL ⊢ <;> omega
            have hPL := R.up_step_parent hTL hEL hUpL
            rw [← hSrc₁] at hP₁
            rw [← hDstL] at hPL
            have hEndMid : eL.src pLast.2 = e₁.dst d₁ := hPL.2.symm.trans hP₁.2
            rw [hEndMid] at hMid
            cases mid with
            | nil =>
              have heidEq : eid₁ = pLast.1 := hP₁.1.symm.trans hPL.1
              have heEq : e₁ = eL := by
                rw [heidEq] at hE₁
                exact Option.some.inj (hE₁.symm.trans hEL)
              have hDirEq : d₁ = !pLast.2 := by
                cases d₁ <;> cases pDir
                · exfalso; subst heEq; simp [pLast, DualEdge.src, DualEdge.dst] at hDn₁ hUpL; omega
                · rfl
                · rfl
                · exfalso; subst heEq; simp [pLast, DualEdge.src, DualEdge.dst] at hDn₁ hUpL; omega
              exact hNB.1 ⟨heidEq, hDirEq⟩
            | cons m0 ms =>
              have hMidNB : NonBacktracking (m0 :: ms) :=
                nonBacktracking_append_left (w₁ := m0 :: ms) (w₂ := [pLast]) hNB.2
              have hMidLen : (m0 :: ms).length ≤ k := by
                simp [List.length_append] at hlen ⊢
                omega
              exact ih (m0 :: ms) (e₁.dst d₁) hMidLen (List.cons_ne_nil _ _) hMidNB hMid
  exact fun w t hne hNB hWalk => hMain w.length w t (Nat.le_refl _) hne hNB hWalk

theorem RootedTreeCert.toSpanningTree {C : DualComplex} {T : Nat → Prop} (R : RootedTreeCert C T) :
    IsSpanningTree C T :=
  ⟨R.valid, R.connected, R.acyclic⟩

/-! ### Explicit `C_4 * C_6` Complex (`10` vertices, `24` tetrahedra, `48` dual edges) -/

def c4c6Tets : List Tet := [
  ⟨0,1,4,5⟩, ⟨0,1,4,9⟩, ⟨0,1,5,6⟩, ⟨0,1,6,7⟩, ⟨0,1,7,8⟩, ⟨0,1,8,9⟩, ⟨0,3,4,5⟩, ⟨0,3,4,9⟩,
  ⟨0,3,5,6⟩, ⟨0,3,6,7⟩, ⟨0,3,7,8⟩, ⟨0,3,8,9⟩, ⟨1,2,4,5⟩, ⟨1,2,4,9⟩, ⟨1,2,5,6⟩, ⟨1,2,6,7⟩,
  ⟨1,2,7,8⟩, ⟨1,2,8,9⟩, ⟨2,3,4,5⟩, ⟨2,3,4,9⟩, ⟨2,3,5,6⟩, ⟨2,3,6,7⟩, ⟨2,3,7,8⟩, ⟨2,3,8,9⟩
]

/-- Dual edges of `C_4 * C_6`, derived deterministically from `c4c6Tets` (not hardcoded). -/
def c4c6Edges : List DualEdge := dualEdgesOfTets c4c6Tets

/-- Canonical `DualComplex` of `C_4 * C_6`, derived directly from `c4c6Tets`. -/
def c4c6Complex : DualComplex := complexOfTets 10 c4c6Tets

def c4c6Orient : List Sign := [Sign.pos, Sign.neg, Sign.pos, Sign.pos, Sign.pos, Sign.pos, Sign.neg, Sign.pos, Sign.neg, Sign.neg, Sign.neg, Sign.neg, Sign.pos, Sign.neg, Sign.pos, Sign.pos, Sign.pos, Sign.pos, Sign.pos, Sign.neg, Sign.pos, Sign.pos, Sign.pos, Sign.pos]

def c4c6PachnerMoves : List PachnerMove := [
  PachnerMove.m23 3 8 9 0 2, PachnerMove.m32 8 9 0 1 2, PachnerMove.m32 3 8 0 2 7, PachnerMove.m41 8 0 1 2 7,
  PachnerMove.m32 3 9 0 2 4, PachnerMove.m41 9 0 1 2 4, PachnerMove.m32 1 7 0 2 6, PachnerMove.m41 7 0 2 3 6,
  PachnerMove.m32 3 4 0 2 5, PachnerMove.m41 3 0 2 5 6, PachnerMove.m41 4 0 1 2 5
]

/-- `C_4 * C_6` is a closed orientable simplicial 3-manifold with all 10 vertex links `S^2`. -/
theorem c4c6_manifold_s2_links :
    checkClosedOrientable3ManifoldDirect 10 c4c6Tets c4c6Orient = true := by decide

/-- Exact 11-move zero-`1-4` Pachner bistellar reduction of `C_4 * C_6` to `∂Δ^4`. -/
theorem c4c6_is_pl_3sphere : PL3SphereCert c4c6Tets :=
  replayPachner_sound c4c6PachnerMoves c4c6Tets rfl

def badTreeList : List Nat := [2, 4, 7, 9, 11, 13, 14, 16, 19, 21, 23, 24, 27, 29, 30, 32, 34, 37, 38, 40, 42, 45, 47]
def goodTreeList : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 35, 36, 42]

def badTreeC4C6 : Nat → Prop := fun eid => badTreeList.contains eid = true
def goodTreeC4C6 : Nat → Prop := fun eid => goodTreeList.contains eid = true

def badTreeParList : List (Nat × Nat) := [(0,0), (7,13), (8,14), (2,2), (10,16), (4,4), (18,42), (11,11), (6,7), (21,45), (9,9), (23,47), (0,24), (17,23), (12,19), (3,27), (15,21), (5,29), (19,30), (13,37), (14,38), (20,32), (16,40), (22,34)]
def badTreeDepList : List Nat := [0, 23, 15, 16, 7, 8, 13, 22, 14, 5, 6, 21, 1, 10, 2, 17, 18, 9, 12, 11, 3, 4, 19, 20]
def goodTreeParList : List (Nat × Nat) := [(0,0), (5,5), (0,1), (2,2), (3,3), (4,4), (18,42), (11,11), (6,7), (8,8), (9,9), (10,10), (0,24), (17,23), (12,19), (14,20), (15,21), (16,22), (12,36), (23,35), (18,31), (20,32), (21,33), (22,34)]
def goodTreeDepList : List Nat := [0, 5, 1, 2, 3, 4, 3, 8, 4, 5, 6, 7, 1, 6, 2, 3, 4, 5, 2, 7, 3, 4, 5, 6]

def checkRootedTreeB (C : DualComplex) (tList : List Nat)
    (parList : List (Nat × Nat)) (depList : List Nat) : Bool :=
  let validOk := tList.all (fun eid => decide (eid < C.edges.length))
  let rootOk := depList.getD 0 1 == 0
  let parOk := (List.range C.numTets).all (fun t =>
    if t == 0 then true
    else
      let pe := parList.getD t (0, 0)
      let p := pe.1
      let eid := pe.2
      tList.contains eid && decide (p < C.numTets) &&
      decide (depList.getD p 0 < depList.getD t 0) &&
      match C.edges[eid]? with
      | none => false
      | some e => (e.u == p && e.v == t) || (e.u == t && e.v == p))
  let uniqOk := tList.all (fun eid =>
    match C.edges[eid]? with
    | none => false
    | some e =>
      let du := depList.getD e.u 0
      let dv := depList.getD e.v 0
      (decide (du < dv) && (parList.getD e.v (0, 0) == (e.u, eid))) ||
      (decide (dv < du) && (parList.getD e.u (0, 0) == (e.v, eid))))
  validOk && rootOk && parOk && uniqOk

theorem checkRootedTreeB_sound (C : DualComplex) (tList : List Nat)
    (parList : List (Nat × Nat)) (depList : List Nat)
    (hchk : checkRootedTreeB C tList parList depList = true) :
    IsSpanningTree C (fun eid => tList.contains eid = true) := by
  unfold checkRootedTreeB at hchk
  simp only [Bool.and_eq_true] at hchk
  have hVal := List.all_eq_true.mp hchk.1.1.1
  have hRoot : depList.getD 0 1 = 0 := by simpa [beq_iff_eq] using hchk.1.1.2
  have hPar := List.all_eq_true.mp hchk.1.2
  have hUniq := List.all_eq_true.mp hchk.2
  have hR : RootedTreeCert C (fun eid => tList.contains eid = true) :=
    { parent := fun t => parList.getD t (0, 0)
      depth := fun t => depList.getD t 0
      valid := by
        intro eid hT
        have hmem : eid ∈ tList := List.contains_iff_mem.mp hT
        exact decide_eq_true_eq.mp (hVal eid hmem)
      rootDepth := by
        cases depList with
        | nil => simp [List.getD] at hRoot
        | cons d0 _ => simpa [List.getD] using hRoot
      parentValid := by
        intro t htPos htLt
        have hmem : t ∈ List.range C.numTets := List.mem_range.mpr htLt
        have ht := hPar t hmem
        have hne0 : (t == 0) = false := beq_false_of_ne (Nat.ne_of_gt htPos)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht
        rcases ht with ⟨⟨⟨hTin, hpLt⟩, hDep⟩, hMatch⟩
        cases hE : C.edges[(parList.getD t (0, 0)).2]? with
        | none => rw [hE] at hMatch; cases hMatch
        | some e =>
          rw [hE] at hMatch
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatch
          have hDep0 : depList.getD (parList.getD t (0, 0)).1 0 < depList.getD t 0 := hDep
          exact ⟨hTin, hpLt, hDep0, e, hE, hMatch⟩
      uniqueParentEdge := by
        intro eid e hT hE
        have hmem : eid ∈ tList := List.contains_iff_mem.mp hT
        have hu := hUniq eid hmem
        rw [hE] at hu
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
        cases hu with
        | inl h1 =>
          left
          exact ⟨h1.1, congrArg Prod.snd h1.2, congrArg Prod.fst h1.2⟩
        | inr h2 =>
          right
          exact ⟨h2.1, congrArg Prod.snd h2.2, congrArg Prod.fst h2.2⟩ }
  exact hR.toSpanningTree

theorem badTree_is_spanning_tree : IsSpanningTree c4c6Complex badTreeC4C6 :=
  checkRootedTreeB_sound c4c6Complex badTreeList badTreeParList badTreeDepList (by decide)

theorem goodTree_is_spanning_tree : IsSpanningTree c4c6Complex goodTreeC4C6 :=
  checkRootedTreeB_sound c4c6Complex goodTreeList goodTreeParList goodTreeDepList (by decide)

def bfsCompFrom (C : DualComplex) (tList : List Nat) (w start : Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat → List Nat
    | 0, vis, _ => vis
    | _, vis, [] => vis
    | fuel + 1, vis, cur :: q =>
      let nbs := tList.foldl (fun acc eid =>
        match C.edges[eid]? with
        | none => acc
        | some e =>
          if e.containsB w then
            if e.u == cur then e.v :: acc
            else if e.v == cur then e.u :: acc
            else acc
          else acc) []
      let (vis', q') := nbs.foldl (fun (vq : List Nat × List Nat) nxt =>
        if vq.1.contains nxt then vq else (nxt :: vq.1, vq.2 ++ [nxt])) (vis, q)
      go fuel vis' q'
  go (C.numTets + 1) [start] [start]

def checkTreeStuckB (C : DualComplex) (tList : List Nat) : Bool :=
  (List.range C.edges.length).all (fun eid =>
    if tList.contains eid then true
    else
      match C.edges[eid]? with
      | none => true
      | some e =>
        [e.a, e.b, e.c].all (fun w =>
          let comp := bfsCompFrom C tList w e.u
          comp.contains e.u && !(comp.contains e.v) &&
          tList.all (fun eid2 =>
            match C.edges[eid2]? with
            | none => true
            | some e2 =>
              if e2.containsB w then
                (comp.contains e2.u == comp.contains e2.v)
              else true)))

theorem checkTreeStuckB_sound (C : DualComplex) (tList : List Nat)
    (hchk : checkTreeStuckB C tList = true) :
    ∀ eid, LegalGluing C (fun i => tList.contains i = true) eid → tList.contains eid = true := by
  intro eid hLeg
  rcases hLeg with ⟨e, hE, w, hw, hR⟩
  have hlt : eid < C.edges.length := by
    apply Classical.byContradiction
    intro hge
    have hnone : C.edges[eid]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hE
    cases hE
  cases hIn : tList.contains eid with
  | true => rfl
  | false =>
    exfalso
    have hall := List.all_eq_true.mp hchk eid (List.mem_range.mpr hlt)
    simp only [hIn, Bool.false_eq_true, ↓reduceIte, hE] at hall
    have hwMem : w ∈ [e.a, e.b, e.c] := by
      rcases hw with rfl | rfl | rfl <;> simp
    have hComp := List.all_eq_true.mp hall w hwMem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hComp
    rcases hComp with ⟨⟨huIn, hvOut⟩, hClosed⟩
    have hClosedAll := List.all_eq_true.mp hClosed
    have hInv : ∀ {x y}, LocalReach C (fun i => tList.contains i = true) w x y →
        (bfsCompFrom C tList w e.u).contains x = true →
        (bfsCompFrom C tList w e.u).contains y = true := by
      intro x y hReach
      induction hReach with
      | refl _ => exact id
      | @step_fwd eid2 e2 _ hT2 hE2 hw2 _ ih =>
        intro hx
        have hmem2 : eid2 ∈ tList := List.contains_iff_mem.mp hT2
        have hEq := hClosedAll eid2 hmem2
        rw [hE2] at hEq
        have hwB : e2.containsB w = true := (e2.containsB_iff w).mpr hw2
        simp only [hwB, ↓reduceIte, beq_iff_eq] at hEq
        exact ih (hEq.symm.trans hx)
      | @step_bwd eid2 e2 _ hT2 hE2 hw2 _ ih =>
        intro hx
        have hmem2 : eid2 ∈ tList := List.contains_iff_mem.mp hT2
        have hEq := hClosedAll eid2 hmem2
        rw [hE2] at hEq
        have hwB : e2.containsB w = true := (e2.containsB_iff w).mpr hw2
        simp only [hwB, ↓reduceIte, beq_iff_eq] at hEq
        exact ih (hEq.trans hx)
    have hvIn := hInv hR huIn
    rw [hvOut] at hvIn
    cases hvIn

theorem badTree_no_legal_outside :
    ∀ eid, LegalGluing c4c6Complex badTreeC4C6 eid → badTreeC4C6 eid :=
  checkTreeStuckB_sound c4c6Complex badTreeList (by decide)

theorem badTree_cannot_complete_2LC :
    ¬ ∃ S : Nat → Prop, ReachableGluing c4c6Complex badTreeC4C6 S ∧
        ∀ eid, eid < c4c6Complex.edges.length → S eid := by
  intro ⟨S, hReach, hAll⟩
  have hSub := stuck_tree_unreachable badTree_no_legal_outside hReach
  have hm : badTreeC4C6 0 := hSub 0 (hAll 0 (by decide))
  have hNotM : ¬ badTreeC4C6 0 := by unfold badTreeC4C6; decide
  exact hNotM hm

def goodScheduleC4C6 : List (Nat × Nat × List (Nat × Bool)) := [
  (0, 0, [(1, true), (2, true), (3, true), (4, true), (5, false)]),
  (6, 0, [(7, true), (8, true), (9, true), (10, true), (11, false)]),
  (12, 4, [(24, true), (36, true), (42, false)]),
  (13, 0, [(0, false), (12, true), (6, true)]),
  (14, 0, [(1, false), (12, true), (7, true)]),
  (15, 0, [(2, false), (14, true), (8, true)]),
  (16, 0, [(3, false), (15, true), (9, true)]),
  (17, 0, [(4, false), (16, true), (10, true)]),
  (18, 1, [(19, true), (20, true), (21, true), (22, true), (23, false)]),
  (25, 1, [(0, false), (24, true), (18, true)]),
  (26, 1, [(1, false), (24, true), (19, true)]),
  (27, 1, [(2, false), (26, true), (20, true)]),
  (28, 1, [(3, false), (27, true), (21, true)]),
  (29, 1, [(4, false), (28, true), (22, true)]),
  (30, 2, [(31, true), (32, true), (33, true), (34, true), (35, false)]),
  (37, 2, [(18, false), (36, true), (30, true)]),
  (38, 2, [(19, false), (36, true), (31, true)]),
  (39, 2, [(20, false), (38, true), (32, true)]),
  (40, 2, [(21, false), (39, true), (33, true)]),
  (41, 2, [(22, false), (40, true), (34, true)]),
  (43, 3, [(6, false), (42, true), (30, true)]),
  (44, 3, [(7, false), (42, true), (31, true)]),
  (45, 3, [(8, false), (44, true), (32, true)]),
  (46, 3, [(9, false), (45, true), (33, true)]),
  (47, 3, [(10, false), (46, true), (34, true)])
]

def checkLocalPathB (C : DualComplex) (glued : List Nat) (w : Nat) :
    Nat → Nat → List (Nat × Bool) → Bool
  | cur, dst, [] => cur == dst
  | cur, dst, (eid, fwd) :: rest =>
    glued.contains eid &&
    match C.edges[eid]? with
    | none => false
    | some e =>
      e.containsB w &&
      if fwd then
        (e.u == cur) && checkLocalPathB C glued w e.v dst rest
      else
        (e.v == cur) && checkLocalPathB C glued w e.u dst rest

theorem checkLocalPathB_sound (C : DualComplex) (glued : List Nat) (w : Nat) :
    ∀ (steps : List (Nat × Bool)) (cur dst : Nat),
      checkLocalPathB C glued w cur dst steps = true →
      LocalReach C (fun i => glued.contains i = true) w cur dst := by
  intro steps
  induction steps with
  | nil =>
    intro cur dst h
    simp only [checkLocalPathB, beq_iff_eq] at h
    subst h
    exact LocalReach.refl cur
  | cons p rest ih =>
    intro cur dst h
    simp only [checkLocalPathB, Bool.and_eq_true] at h
    rcases h with ⟨hIn, hMatch⟩
    cases hE : C.edges[p.1]? with
    | none => rw [hE] at hMatch; cases hMatch
    | some e =>
      rw [hE] at hMatch
      simp only [Bool.and_eq_true] at hMatch
      have hw : e.contains w := (e.containsB_iff w).mp hMatch.1
      cases hp2 : p.2
      · simp only [hp2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hMatch
        rw [← hMatch.2.1]
        exact LocalReach.step_bwd hIn hE hw (ih e.u dst hMatch.2.2)
      · simp only [hp2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hMatch
        rw [← hMatch.2.1]
        exact LocalReach.step_fwd hIn hE hw (ih e.v dst hMatch.2.2)

def checkScheduleB (C : DualComplex) : List Nat → List (Nat × Nat × List (Nat × Bool)) → Bool
  | glued, [] => (List.range C.edges.length).all (fun eid => glued.contains eid)
  | glued, (eid, w, steps) :: rest =>
    match C.edges[eid]? with
    | none => false
    | some e =>
      e.containsB w && checkLocalPathB C glued w e.u e.v steps &&
      checkScheduleB C (eid :: glued) rest

theorem checkScheduleB_sound (C : DualComplex) (S₀ : Nat → Prop) :
    ∀ (sched : List (Nat × Nat × List (Nat × Bool))) (glued : List Nat) (S : Nat → Prop),
      ReachableGluing C S₀ S →
      (∀ i, glued.contains i = true → S i) →
      checkScheduleB C glued sched = true →
      ∃ S_all : Nat → Prop, ReachableGluing C S₀ S_all ∧ ∀ eid, eid < C.edges.length → S_all eid := by
  intro sched
  induction sched with
  | nil =>
    intro glued S hReach hSub hchk
    refine ⟨S, hReach, ?_⟩
    intro eid hlt
    exact hSub eid (List.all_eq_true.mp hchk eid (List.mem_range.mpr hlt))
  | cons item rest ih =>
    intro glued S hReach hSub hchk
    rcases item with ⟨eid, w, steps⟩
    simp only [checkScheduleB] at hchk
    cases hE : C.edges[eid]? with
    | none => rw [hE] at hchk; cases hchk
    | some e =>
      rw [hE] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hw : e.contains w := (e.containsB_iff w).mp hchk.1.1
      have hLoc : LocalReach C (fun i => glued.contains i = true) w e.u e.v :=
        checkLocalPathB_sound C glued w steps e.u e.v hchk.1.2
      have hLeg : LegalGluing C S eid := ⟨e, hE, w, hw, hLoc.mono hSub⟩
      have hReach' : ReachableGluing C S₀ (insertEdge S eid) := ReachableGluing.step hReach hLeg
      have hSub' : ∀ i, (eid :: glued).contains i = true → insertEdge S eid i := by
        intro i hi
        have hmem := List.contains_iff_mem.mp hi
        cases hmem with
        | head => exact Or.inl rfl
        | tail _ hm => exact Or.inr (hSub i (List.contains_iff_mem.mpr hm))
      exact ih (eid :: glued) (insertEdge S eid) hReach' hSub' hchk.2

/-- **Theorem 1.5 (Part 3 — `C_4 * C_6` IS 2-LC via `goodTreeC4C6`):** -/
theorem c4c6_is2LC : Is2LC c4c6Complex :=
  ⟨goodTreeC4C6, goodTree_is_spanning_tree,
    checkScheduleB_sound c4c6Complex goodTreeC4C6 goodScheduleC4C6 goodTreeList goodTreeC4C6
      ReachableGluing.base (fun _ h => h) (by decide)⟩

end Non2LC3SphereCert
