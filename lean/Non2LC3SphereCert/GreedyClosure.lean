/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.TwoLC

namespace Non2LC3SphereCert

/-- Adjoin a list of edge indices sequentially to an edge set `S`. -/
def insertEdges (S : Nat → Prop) : List Nat → (Nat → Prop)
  | [] => S
  | eid :: rest => insertEdges (insertEdge S eid) rest

theorem insertEdges_mono_base (S : Nat → Prop) (es : List Nat) (i : Nat) (hi : S i) :
    insertEdges S es i := by
  induction es generalizing S with
  | nil => exact hi
  | cons eid rest ih => exact ih (insertEdge S eid) (Or.inr hi)

theorem insertEdges_mem (S : Nat → Prop) (es : List Nat) {i : Nat} (hi : i ∈ es) :
    insertEdges S es i := by
  induction es generalizing S with
  | nil => cases hi
  | cons eid rest ih =>
    cases hi with
    | head => exact insertEdges_mono_base (insertEdge S i) rest i (Or.inl rfl)
    | @tail eid _ hmem => exact ih (insertEdge S eid) hmem

theorem insertEdges_elim (S : Nat → Prop) (es : List Nat) {i : Nat} (hi : insertEdges S es i) :
    S i ∨ i ∈ es := by
  induction es generalizing S with
  | nil => exact Or.inl hi
  | cons eid rest ih =>
    cases ih (insertEdge S eid) hi with
    | inl hIns =>
      cases hIns with
      | inl hEq => exact Or.inr (hEq ▸ List.mem_cons_self ..)
      | inr hS => exact Or.inl hS
    | inr hMem => exact Or.inr (List.mem_cons_of_mem eid hMem)

/-- If every edge in `es` is legal from `S`, then adjoining them sequentially stays reachable. -/
theorem reachable_insertEdges_of_all_legal {C : DualComplex} {S₀ S : Nat → Prop}
    (hReach : ReachableGluing C S₀ S) (es : List Nat)
    (hAll : ∀ eid ∈ es, LegalGluing C S eid) :
    ReachableGluing C S₀ (insertEdges S es) := by
  suffices hGen : ∀ (S' : Nat → Prop),
      ReachableGluing C S₀ S' →
      (∀ i, S i → S' i) →
      ReachableGluing C S₀ (insertEdges S' es) by
    exact hGen S hReach (fun _ h => h)
  induction es with
  | nil =>
    intro S' hR _
    exact hR
  | cons eid rest ih =>
    intro S' hR hSub
    have hLeg : LegalGluing C S' eid := (hAll eid (List.mem_cons_self ..)).mono hSub
    have hStep : ReachableGluing C S₀ (insertEdge S' eid) := ReachableGluing.step hR hLeg
    exact ih (fun x hx => hAll x (List.mem_cons_of_mem eid hx))
      (insertEdge S' eid) hStep (fun i hi => Or.inr (hSub i hi))

/-- One parallel greedy round: adjoin every edge currently legal from `S`. -/
def greedyRound (C : DualComplex) (S : Nat → Prop) : Nat → Prop :=
  fun eid => S eid ∨ LegalGluing C S eid

/-- Iterated greedy closure for `n` rounds. -/
def greedyIter (C : DualComplex) (S₀ : Nat → Prop) : Nat → (Nat → Prop)
  | 0 => S₀
  | n + 1 => greedyRound C (greedyIter C S₀ n)

/-- The canonical fixed-tree greedy closure (after `C.edges.length` rounds). -/
def GreedyClosure (C : DualComplex) (S₀ : Nat → Prop) : Nat → Prop :=
  greedyIter C S₀ C.edges.length

theorem greedyRound_mono {C : DualComplex} {S₁ S₂ : Nat → Prop}
    (hSub : ∀ i, S₁ i → S₂ i) : ∀ i, greedyRound C S₁ i → greedyRound C S₂ i := by
  intro i hi
  cases hi with
  | inl hS => exact Or.inl (hSub i hS)
  | inr hL => exact Or.inr (hL.mono hSub)

theorem greedyIter_mono_steps (C : DualComplex) (S₀ : Nat → Prop) (n : Nat) :
    ∀ i, greedyIter C S₀ n i → greedyIter C S₀ (n + 1) i :=
  fun _ h => Or.inl h

theorem greedyIter_mono_le (C : DualComplex) (S₀ : Nat → Prop) {m n : Nat} (hmn : m ≤ n) :
    ∀ i, greedyIter C S₀ m i → greedyIter C S₀ n i := by
  induction hmn with
  | refl => intro _ h; exact h
  | step _ ih => intro i hi; exact Or.inl (ih i hi)

/-- Fixed-point theorem: if `greedyRound C S` adds no new edge to `S`, then EVERY
reachable gluing state from `S` is contained in `S`! -/
theorem reachable_subset_of_closed {C : DualComplex} {S₀ Sclosed : Nat → Prop}
    (hBase : ∀ i, S₀ i → Sclosed i)
    (hClosed : ∀ eid, LegalGluing C Sclosed eid → Sclosed eid)
    {S' : Nat → Prop} (hReach : ReachableGluing C S₀ S') :
    ∀ i, S' i → Sclosed i := by
  induction hReach with
  | base => exact hBase
  | step _ hLegal ih =>
    intro i hi
    cases hi with
    | inl hEq =>
      subst hEq
      exact hClosed _ (hLegal.mono ih)
    | inr hOld => exact ih i hOld

/-- In particular, if NO edge outside `S₀` is legal from `S₀` (a stuck tree!),
then NO legal gluing sequence from `S₀` can ever add any edge outside `S₀`. -/
theorem stuck_tree_unreachable {C : DualComplex} {T : Nat → Prop}
    (hStuck : ∀ eid, LegalGluing C T eid → T eid)
    {S' : Nat → Prop} (hReach : ReachableGluing C T S') :
    ∀ eid, S' eid → T eid :=
  reachable_subset_of_closed (fun _ h => h) hStuck hReach

/-- Count of edges in `{0, ..., m - 1}` satisfying `P` (using classical decidability). -/
noncomputable def countUnder (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => countUnder P m + if Classical.propDecidable (P m) |>.decide then 1 else 0

theorem countUnder_le (P : Nat → Prop) (m : Nat) : countUnder P m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countUnder]
    split <;> omega

theorem countUnder_mono {P Q : Nat → Prop} (hSub : ∀ i, P i → Q i) (m : Nat) :
    countUnder P m ≤ countUnder Q m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countUnder]
    by_cases hP : P k
    · have hQ : Q k := hSub k hP
      simp [hP, hQ]
      exact ih
    · by_cases hQ : Q k
      · simp [hP, hQ]; omega
      · simp [hP, hQ]; exact ih

theorem countUnder_strict_lt {P Q : Nat → Prop} (hSub : ∀ i, P i → Q i)
    {m idx : Nat} (hIdx : idx < m) (hNotP : ¬ P idx) (hQ : Q idx) :
    countUnder P m < countUnder Q m := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [countUnder]
    by_cases hEq : idx = k
    · subst hEq
      have hle := countUnder_mono hSub idx
      simp [hNotP, hQ]
      omega
    · have hlt : idx < k := by omega
      have hStrict := ih hlt
      by_cases hPk : P k
      · have hQk : Q k := hSub k hPk
        simp [hPk, hQk]
        omega
      · by_cases hQk : Q k
        · simp [hPk, hQk]; omega
        · simp [hPk, hQk]; omega

/-- Finite list of all dual edges currently legal from `S` (via classical decidability). -/
noncomputable def legalList (C : DualComplex) (S : Nat → Prop) : List Nat :=
  (List.range C.edges.length).filter (fun eid => (Classical.propDecidable (LegalGluing C S eid)).decide)

theorem legalList_sound (C : DualComplex) (S : Nat → Prop) :
    ∀ eid ∈ legalList C S, LegalGluing C S eid := by
  intro eid hmem
  simp only [legalList, List.mem_filter] at hmem
  exact @of_decide_eq_true _ (Classical.propDecidable _) hmem.2

theorem legalList_complete (C : DualComplex) (S : Nat → Prop) {eid : Nat}
    (hLeg : LegalGluing C S eid) : eid ∈ legalList C S := by
  have hlt : eid < C.edges.length := by
    rcases hLeg with ⟨e, hE, _, _, _⟩
    apply Classical.byContradiction
    intro hge
    have hnone : C.edges[eid]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hE
    cases hE
  simp only [legalList, List.mem_filter, List.mem_range]
  exact ⟨hlt, @decide_eq_true _ (Classical.propDecidable _) hLeg⟩

theorem insertEdges_legalList_eq_greedyRound (C : DualComplex) (S : Nat → Prop) :
    insertEdges S (legalList C S) = greedyRound C S := by
  funext eid
  apply propext
  constructor
  · intro h
    cases insertEdges_elim S (legalList C S) h with
    | inl hS => exact Or.inl hS
    | inr hMem => exact Or.inr (legalList_sound C S eid hMem)
  · intro h
    cases h with
    | inl hS => exact insertEdges_mono_base S (legalList C S) eid hS
    | inr hLeg => exact insertEdges_mem S (legalList C S) (legalList_complete C S hLeg)

theorem greedyIter_reachable (C : DualComplex) (S₀ : Nat → Prop) :
    ∀ n : Nat, ReachableGluing C S₀ (greedyIter C S₀ n)
  | 0 => ReachableGluing.base
  | n + 1 => by
    have ih := greedyIter_reachable C S₀ n
    have hStep := reachable_insertEdges_of_all_legal ih (legalList C (greedyIter C S₀ n))
      (legalList_sound C (greedyIter C S₀ n))
    rw [insertEdges_legalList_eq_greedyRound] at hStep
    exact hStep

/-- **Reachability of Fixed-Tree Greedy Closure (Theorem 1.5, part (a)):**
`GreedyClosure C S₀` is reachable from `S₀` by a finite legal 2-LC gluing sequence! -/
theorem greedyClosure_reachable (C : DualComplex) (S₀ : Nat → Prop) :
    ReachableGluing C S₀ (GreedyClosure C S₀) :=
  greedyIter_reachable C S₀ C.edges.length

/-- Fixed-point stabilization: `GreedyClosure C S₀` is closed under legal gluings! -/
theorem greedyClosure_closed (C : DualComplex) (S₀ : Nat → Prop) :
    ∀ eid, LegalGluing C (GreedyClosure C S₀) eid → GreedyClosure C S₀ eid := by
  have hFix : ∃ k ≤ C.edges.length,
      ∀ eid, eid < C.edges.length →
        greedyIter C S₀ (k + 1) eid → greedyIter C S₀ k eid := by
    apply Classical.byContradiction
    intro hNo
    have hStrict : ∀ k, k ≤ C.edges.length →
        countUnder (greedyIter C S₀ k) C.edges.length <
        countUnder (greedyIter C S₀ (k + 1)) C.edges.length := by
      intro k hk
      have hExists : ∃ eid, eid < C.edges.length ∧
          greedyIter C S₀ (k + 1) eid ∧ ¬ greedyIter C S₀ k eid := by
        apply Classical.byContradiction
        intro hAll
        apply hNo
        refine ⟨k, hk, ?_⟩
        intro eid hlt hnext
        apply Classical.byContradiction
        intro hnot
        exact hAll ⟨eid, hlt, hnext, hnot⟩
      rcases hExists with ⟨eid, hlt, hnext, hnot⟩
      exact countUnder_strict_lt (greedyIter_mono_steps C S₀ k) hlt hnot hnext
    have hLower : ∀ k, k ≤ C.edges.length + 1 →
        k ≤ countUnder (greedyIter C S₀ k) C.edges.length := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hj1 : j ≤ C.edges.length := by omega
        have h1 := ih (by omega)
        have h2 := hStrict j hj1
        omega
    have hBig := hLower (C.edges.length + 1) (Nat.le_refl _)
    have hCap := countUnder_le (greedyIter C S₀ (C.edges.length + 1)) C.edges.length
    omega
  rcases hFix with ⟨k, hk, hFixK⟩
  have hClosedK : ∀ eid, LegalGluing C (greedyIter C S₀ k) eid → greedyIter C S₀ k eid := by
    intro eid hLeg
    rcases hLeg with ⟨e, hE, w, hw, hR⟩
    have hlt : eid < C.edges.length := by
      apply Classical.byContradiction
      intro hge
      have hnone : C.edges[eid]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hE
      cases hE
    exact hFixK eid hlt (Or.inr ⟨e, hE, w, hw, hR⟩)
  have hConst : ∀ d i, greedyIter C S₀ (k + d) i → greedyIter C S₀ k i := by
    intro d
    induction d with
    | zero => intro _ h; exact h
    | succ d ih =>
      intro i hi
      cases hi with
      | inl hprev => exact ih i hprev
      | inr hleg => exact hClosedK i (hleg.mono ih)
  intro eid hLeg
  have hEqLen : k + (C.edges.length - k) = C.edges.length := Nat.add_sub_of_le hk
  have hSubBack : ∀ i, GreedyClosure C S₀ i → greedyIter C S₀ k i := by
    intro i hi
    unfold GreedyClosure at hi
    rw [← hEqLen] at hi
    exact hConst (C.edges.length - k) i hi
  have hInK : greedyIter C S₀ k eid := hClosedK eid (hLeg.mono hSubBack)
  exact greedyIter_mono_le C S₀ hk eid hInK

/-- Confluence & Maximality of Fixed-Tree Greedy Closure (Theorem 1.5, part (a)):
Every state reachable by ANY legal gluing sequence from `S₀` is contained in `GreedyClosure C S₀`! -/
theorem greedyClosure_maximal (C : DualComplex) (S₀ : Nat → Prop)
    {S' : Nat → Prop} (hReach : ReachableGluing C S₀ S') :
    ∀ eid, S' eid → GreedyClosure C S₀ eid :=
  reachable_subset_of_closed
    (greedyIter_mono_le C S₀ (Nat.zero_le _))
    (greedyClosure_closed C S₀)
    hReach

/-- **Exact Fixed-Tree Completion Equivalence (Theorem 1.5, part (a)):**
A dual spanning tree `T` admits a completing legal 2-LC gluing sequence if and only if
its greedy closure `GreedyClosure C T` contains every dual edge of `C`. -/
theorem tree_completes_iff_greedyClosure_full (C : DualComplex) (T : Nat → Prop) :
    (∃ S_all : Nat → Prop, ReachableGluing C T S_all ∧ ∀ eid, eid < C.edges.length → S_all eid) ↔
    (∀ eid, eid < C.edges.length → GreedyClosure C T eid) := by
  constructor
  · rintro ⟨S_all, hReach, hAll⟩ eid hlt
    exact greedyClosure_maximal C T hReach eid (hAll eid hlt)
  · intro hFull
    exact ⟨GreedyClosure C T, greedyClosure_reachable C T, hFull⟩

end Non2LC3SphereCert
