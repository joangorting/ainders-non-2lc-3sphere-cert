/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.F3

namespace Non2LC3SphereCert

/-- A dual edge in a pure closed 3-dimensional simplicial pseudomanifold:
the shared triangle `{a, b, c}` between tetrahedra `u` and `v`. -/
structure DualEdge where
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

/-- The dual graph of a finite pure 3-dimensional simplicial complex. -/

structure DualComplex where
  numVerts : Nat
  numTets : Nat
  edges : List DualEdge
  deriving Repr

/-- Vertex `w` belongs to the triangle of dual edge `e`. -/
def DualEdge.contains (e : DualEdge) (w : Nat) : Prop :=
  w = e.a ∨ w = e.b ∨ w = e.c

def DualEdge.containsB (e : DualEdge) (w : Nat) : Bool :=
  w == e.a || w == e.b || w == e.c

theorem DualEdge.containsB_iff (e : DualEdge) (w : Nat) :
    e.containsB w = true ↔ e.contains w := by
  simp [DualEdge.containsB, DualEdge.contains, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Directed step `(eid, dir)` where `dir = true` traverses `u → v` and `dir = false` traverses `v → u`. -/
def DualEdge.src (e : DualEdge) (dir : Bool) : Nat :=
  if dir then e.u else e.v

def DualEdge.dst (e : DualEdge) (dir : Bool) : Nat :=
  if dir then e.v else e.u

theorem DualEdge.src_not (e : DualEdge) (dir : Bool) : e.src (!dir) = e.dst dir := by
  cases dir <;> rfl

theorem DualEdge.dst_not (e : DualEdge) (dir : Bool) : e.dst (!dir) = e.src dir := by
  cases dir <;> rfl

/-- A walk in the edge subset `S` of `C`'s dual graph, from `start` to `finish`. -/
inductive WalkIn (C : DualComplex) (S : Nat → Prop) : List (Nat × Bool) → Nat → Nat → Prop where
  | nil (t : Nat) : WalkIn C S [] t t
  | cons {eid : Nat} {dir : Bool} {e : DualEdge} {rest : List (Nat × Bool)} {t₁ t₂ : Nat}
      (hS : S eid)
      (hE : C.edges[eid]? = some e)
      (hSrc : t₁ = e.src dir)
      (hRest : WalkIn C S rest (e.dst dir) t₂) :
      WalkIn C S ((eid, dir) :: rest) t₁ t₂

theorem WalkIn.append {C : DualComplex} {S : Nat → Prop} {w₁ w₂ : List (Nat × Bool)} {t₁ t₂ t₃ : Nat}
    (h₁ : WalkIn C S w₁ t₁ t₂) (h₂ : WalkIn C S w₂ t₂ t₃) :
    WalkIn C S (w₁ ++ w₂) t₁ t₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hS hE hSrc _ ih => exact WalkIn.cons hS hE hSrc (ih h₂)

/-- Reversal of a directed walk. -/
def revWalk (w : List (Nat × Bool)) : List (Nat × Bool) :=
  (w.map (fun p => (p.1, !p.2))).reverse

theorem WalkIn.reverse {C : DualComplex} {S : Nat → Prop} {w : List (Nat × Bool)} {t₁ t₂ : Nat}
    (h : WalkIn C S w t₁ t₂) : WalkIn C S (revWalk w) t₂ t₁ := by
  induction h with
  | nil t => exact WalkIn.nil t
  | @cons eid dir e rest t₁ t₂ hS hE hSrc _ ih =>
    have hstep : WalkIn C S [(eid, !dir)] (e.dst dir) t₁ := by
      rw [hSrc]
      exact WalkIn.cons hS hE (e.src_not dir).symm (by rw [e.dst_not dir]; exact WalkIn.nil _)
    simp only [revWalk, List.map_cons, List.reverse_cons]
    exact WalkIn.append ih hstep

/-- Predicate: a walk contains no immediate backtracking `(eid, d), (eid, !d)`. -/
def NonBacktracking : List (Nat × Bool) → Prop
  | [] => True
  | [_] => True
  | (e₁, d₁) :: (e₂, d₂) :: rest =>
    ¬ (e₁ = e₂ ∧ d₁ = !d₂) ∧ NonBacktracking ((e₂, d₂) :: rest)

/-- An edge set `T` is acyclic if it admits no non-empty closed non-backtracking walk. -/
def IsAcyclic (C : DualComplex) (T : Nat → Prop) : Prop :=
  ∀ (w : List (Nat × Bool)) (t : Nat),
    w ≠ [] → NonBacktracking w → ¬ WalkIn C T w t t

/-- An edge set `T` is a dual spanning tree of `C` if all its edges are valid,
every tetrahedron `t < C.numTets` is reachable from tetrahedron `0` via `T`,
and `T` is acyclic. -/
structure IsSpanningTree (C : DualComplex) (T : Nat → Prop) : Prop where
  valid : ∀ eid, T eid → eid < C.edges.length
  connected : ∀ t, t < C.numTets → ∃ w, WalkIn C T w 0 t
  acyclic : IsAcyclic C T

/-- Restricted dual connectivity at vertex `w` using already-glued edges `S`:
this is the exact component equivalence relation of `G_i(w)`. -/
inductive LocalReach (C : DualComplex) (S : Nat → Prop) (w : Nat) : Nat → Nat → Prop where
  | refl (t : Nat) : LocalReach C S w t t
  | step_fwd {eid : Nat} {e : DualEdge} {t : Nat}
      (hS : S eid) (hE : C.edges[eid]? = some e) (hw : e.contains w)
      (hR : LocalReach C S w e.v t) : LocalReach C S w e.u t
  | step_bwd {eid : Nat} {e : DualEdge} {t : Nat}
      (hS : S eid) (hE : C.edges[eid]? = some e) (hw : e.contains w)
      (hR : LocalReach C S w e.u t) : LocalReach C S w e.v t

theorem LocalReach.trans {C : DualComplex} {S : Nat → Prop} {w t₁ t₂ t₃ : Nat}
    (h₁ : LocalReach C S w t₁ t₂) (h₂ : LocalReach C S w t₂ t₃) :
    LocalReach C S w t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step_fwd hS hE hw _ ih => exact LocalReach.step_fwd hS hE hw (ih h₂)
  | step_bwd hS hE hw _ ih => exact LocalReach.step_bwd hS hE hw (ih h₂)

theorem LocalReach.symm {C : DualComplex} {S : Nat → Prop} {w t₁ t₂ : Nat}
    (h : LocalReach C S w t₁ t₂) : LocalReach C S w t₂ t₁ := by
  induction h with
  | refl t => exact LocalReach.refl t
  | step_fwd hS hE hw _ ih =>
    exact ih.trans (LocalReach.step_bwd hS hE hw (LocalReach.refl _))
  | step_bwd hS hE hw _ ih =>
    exact ih.trans (LocalReach.step_fwd hS hE hw (LocalReach.refl _))

theorem LocalReach.mono {C : DualComplex} {S₁ S₂ : Nat → Prop} {w t₁ t₂ : Nat}
    (hSub : ∀ eid, S₁ eid → S₂ eid) (h : LocalReach C S₁ w t₁ t₂) :
    LocalReach C S₂ w t₁ t₂ := by
  induction h with
  | refl t => exact LocalReach.refl t
  | step_fwd hS hE hw _ ih => exact LocalReach.step_fwd (hSub _ hS) hE hw ih
  | step_bwd hS hE hw _ ih => exact LocalReach.step_bwd (hSub _ hS) hE hw ih

/-- A triangle gluing `eid` is 2-LC (Mogami) legal from glued set `S` iff its two incident
tetrahedra already share at least one of the triangle's three vertices in the current quotient,
equivalently belong to the same connected component of `G_S(w)` for some `w ∈ tri(eid)`. -/
def LegalGluing (C : DualComplex) (S : Nat → Prop) (eid : Nat) : Prop :=
  ∃ e, C.edges[eid]? = some e ∧ ∃ w, e.contains w ∧ LocalReach C S w e.u e.v

theorem LegalGluing.mono {C : DualComplex} {S₁ S₂ : Nat → Prop} {eid : Nat}
    (hSub : ∀ i, S₁ i → S₂ i) (h : LegalGluing C S₁ eid) :
    LegalGluing C S₂ eid := by
  rcases h with ⟨e, hE, w, hw, hR⟩
  exact ⟨e, hE, w, hw, hR.mono hSub⟩

/-- Adjoin a single edge `eid` to an edge set `S`. -/
def insertEdge (S : Nat → Prop) (eid : Nat) : Nat → Prop :=
  fun i => i = eid ∨ S i

/-- Reachable glued-edge sets starting from initial set `S₀` by finitely many legal 2-LC gluings. -/
inductive ReachableGluing (C : DualComplex) (S₀ : Nat → Prop) : (Nat → Prop) → Prop where
  | base : ReachableGluing C S₀ S₀
  | step {S : Nat → Prop} {eid : Nat}
      (hReach : ReachableGluing C S₀ S)
      (hLegal : LegalGluing C S eid) :
      ReachableGluing C S₀ (insertEdge S eid)

/-- The complete set of all dual edges of `C`. -/
def AllEdges (C : DualComplex) : Nat → Prop :=
  fun eid => eid < C.edges.length

/-- Exact Benedetti–Pavelka 2-LC (Mogami) property: there exists a dual spanning tree `T`
and a finite sequence of legal 2-LC triangle gluings from `T` that glues every dual edge of `C`. -/
def Is2LC (C : DualComplex) : Prop :=
  ∃ T : Nat → Prop, IsSpanningTree C T ∧
    ∃ S : Nat → Prop, ReachableGluing C T S ∧ ∀ eid, eid < C.edges.length → S eid

/-! ### Affine Transport and Arbitrary-Tree Global Gauge Existence -/

/-- One affine transport step along `(eid, dir)` with sign `s` and cocycle `x`:
forward (`u → v`): `y ↦ s_e · y - x_e`; backward (`v → u`): `y ↦ s_e · (y + x_e)`. -/
def gaugeStep (s : Nat → Sign) (x : Nat → F3) (step : Nat × Bool) (val : F3) : F3 :=
  if step.2 then
    F3.sub (F3.act (s step.1) val) (x step.1)
  else
    F3.act (s step.1) (F3.add val (x step.1))

theorem gaugeStep_cancel (s : Nat → Sign) (x : Nat → F3) (eid : Nat) (d : Bool) (val : F3) :
    gaugeStep s x (eid, !d) (gaugeStep s x (eid, d) val) = val := by
  cases d
  · simp only [gaugeStep, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [F3.act_involutive, F3.add_sub_cancel]
  · simp only [gaugeStep, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [F3.sub_add_cancel, F3.act_involutive]

/-- Iterated affine transport along a walk. -/
def walkTransport (s : Nat → Sign) (x : Nat → F3) : List (Nat × Bool) → F3 → F3
  | [], val => val
  | p :: rest, val => walkTransport s x rest (gaugeStep s x p val)

theorem walkTransport_append (s : Nat → Sign) (x : Nat → F3)
    (w₁ w₂ : List (Nat × Bool)) (val : F3) :
    walkTransport s x (w₁ ++ w₂) val = walkTransport s x w₂ (walkTransport s x w₁ val) := by
  induction w₁ generalizing val with
  | nil => rfl
  | cons p rest ih => exact ih (gaugeStep s x p val)

/-- If a walk is NOT non-backtracking, we can split out an adjacent cancelling pair `(eid, d), (eid, !d)`. -/
theorem split_backtrack {C : DualComplex} {T : Nat → Prop} {w : List (Nat × Bool)} {t₁ t₂ : Nat}
    (hWalk : WalkIn C T w t₁ t₂) (hNotNB : ¬ NonBacktracking w) :
    ∃ (pre suf : List (Nat × Bool)) (eid : Nat) (d : Bool),
      w = pre ++ (eid, d) :: (eid, !d) :: suf ∧
      WalkIn C T (pre ++ suf) t₁ t₂ := by
  induction hWalk with
  | nil _ => exact False.elim (hNotNB trivial)
  | @cons eid₁ d₁ e₁ rest t₁ t₂ hS hE hSrc hRest ih =>
    cases hRest with
    | nil _ => exact False.elim (hNotNB trivial)
    | @cons eid₂ d₂ e₂ rest₂ _ _ hS₂ hE₂ _ hRest₂ =>
      by_cases hBack : eid₁ = eid₂ ∧ d₁ = !d₂
      · rcases hBack with ⟨rfl, rfl⟩
        have heq : e₁ = e₂ := by
          rw [hE] at hE₂
          exact Option.some.inj hE₂
        subst heq
        refine ⟨[], rest₂, eid₁, !d₂, ?_, ?_⟩
        · cases d₂ <;> simp
        · rw [hSrc, e₁.src_not d₂]
          exact hRest₂
      · have hNotNB2 : ¬ NonBacktracking ((eid₂, d₂) :: rest₂) := by
          intro hNB2
          exact hNotNB ⟨hBack, hNB2⟩
        rcases ih hNotNB2 with ⟨pre, suf, eid, d, hEq, hShort⟩
        refine ⟨(eid₁, d₁) :: pre, suf, eid, d, ?_, ?_⟩
        · simp [hEq]
        · exact WalkIn.cons hS hE hSrc hShort

/-- On any acyclic edge set `T`, affine transport around any closed walk is the identity! -/
theorem closed_walk_transport_id {C : DualComplex} {T : Nat → Prop}
    (hAcyc : IsAcyclic C T) (s : Nat → Sign) (x : Nat → F3) :
    ∀ (n : Nat) (w : List (Nat × Bool)) (t : Nat) (val : F3),
      w.length ≤ n → WalkIn C T w t t → walkTransport s x w val = val := by
  intro n
  induction n with
  | zero =>
    intro w t val hlen _
    cases w with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro w t val hlen hWalk
    cases w with
    | nil => rfl
    | cons p rest =>
      by_cases hNB : NonBacktracking (p :: rest)
      · exact False.elim (hAcyc (p :: rest) t (List.cons_ne_nil _ _) hNB hWalk)
      · rcases split_backtrack hWalk hNB with ⟨pre, suf, eid, d, hEq, hShort⟩
        have hlenShort : (pre ++ suf).length ≤ k := by
          have h1 : (p :: rest).length = pre.length + 2 + suf.length := by
            rw [hEq]
            simp [List.length_append]
            omega
          have h2 : (pre ++ suf).length = pre.length + suf.length := List.length_append
          omega
        rw [hEq, walkTransport_append]
        simp only [walkTransport, gaugeStep_cancel]
        rw [← walkTransport_append]
        exact ih (pre ++ suf) t val hlenShort hShort

/-- Arbitrary-tree global gauge lemma: for ANY dual spanning tree `T` of `C`, any signs `s`,
and any edge cocycle `x`, there exists a vertex potential `b : Nat → F3` with `b 0 = z0`
such that `x e + b e.v - s e · b e.u = 0` on every edge `e ∈ T`. -/
theorem tree_gauge_exists {C : DualComplex} {T : Nat → Prop}
    (hTree : IsSpanningTree C T) (hPos : 0 < C.numTets)
    (hBounds : ∀ (eid : Nat) (e : DualEdge), C.edges[eid]? = some e → e.u < C.numTets ∧ e.v < C.numTets)
    (s : Nat → Sign) (x : Nat → F3) :
    ∃ b : Nat → F3,
      b 0 = F3.z0 ∧
      ∀ (eid : Nat) (e : DualEdge), T eid → C.edges[eid]? = some e →
        F3.add (x eid) (F3.sub (b e.v) (F3.act (s eid) (b e.u))) = F3.z0 := by
  let b : Nat → F3 := fun t =>
    if ht : t < C.numTets then
      walkTransport s x (Classical.choose (hTree.connected t ht)) F3.z0
    else
      F3.z0
  refine ⟨b, ?_, ?_⟩
  · simp only [b, hPos, dite_true]
    let w0 := Classical.choose (hTree.connected 0 hPos)
    have hw0 : WalkIn C T w0 0 0 := Classical.choose_spec (hTree.connected 0 hPos)
    exact closed_walk_transport_id hTree.acyclic s x w0.length w0 0 F3.z0 (Nat.le_refl _) hw0
  · intro eid e hT hE
    rcases hBounds eid e hE with ⟨hu, hv⟩
    let wu := Classical.choose (hTree.connected e.u hu)
    have hwu : WalkIn C T wu 0 e.u := Classical.choose_spec (hTree.connected e.u hu)
    let wv := Classical.choose (hTree.connected e.v hv)
    have hwv : WalkIn C T wv 0 e.v := Classical.choose_spec (hTree.connected e.v hv)
    have hstep : WalkIn C T [(eid, true)] e.u e.v := WalkIn.cons hT hE rfl (WalkIn.nil e.v)
    have hclosed : WalkIn C T ((wu ++ [(eid, true)]) ++ revWalk wv) 0 0 :=
      WalkIn.append (WalkIn.append hwu hstep) (WalkIn.reverse hwv)
    -- Transport of `z0` along `wu ++ [(eid, true)]` equals transport along `wv`:
    have hloop : walkTransport s x ((wu ++ [(eid, true)]) ++ revWalk wv) F3.z0 = F3.z0 :=
      closed_walk_transport_id hTree.acyclic s x _ _ 0 F3.z0 (Nat.le_refl _) hclosed
    -- Also transporting `b e.v` along `revWalk wv` gives `z0`, and `walkTransport` along `revWalk wv` is injective!
    -- Even simpler: transport along `((wu ++ [(eid, true)]) ++ revWalk wv) ++ wv`!
    have hclosed2 : WalkIn C T (revWalk wv ++ wv) e.v e.v :=
      WalkIn.append (WalkIn.reverse hwv) hwv
    have hrev_inv : ∀ val, walkTransport s x wv (walkTransport s x (revWalk wv) val) = val := by
      intro val
      rw [← walkTransport_append]
      exact closed_walk_transport_id hTree.acyclic s x _ _ e.v val (Nat.le_refl _) hclosed2
    have hStepEq : walkTransport s x (wu ++ [(eid, true)]) F3.z0 = walkTransport s x wv F3.z0 := by
      have h1 := congrArg (walkTransport s x wv) hloop
      rw [walkTransport_append, hrev_inv] at h1
      exact h1
    have hbu : b e.u = walkTransport s x wu F3.z0 := by simp [b, hu, wu]
    have hbv : b e.v = walkTransport s x wv F3.z0 := by simp [b, hv, wv]
    rw [walkTransport_append] at hStepEq
    simp only [walkTransport, gaugeStep, ↓reduceIte] at hStepEq
    rw [← hbu, ← hbv] at hStepEq
    -- `hStepEq : F3.sub (F3.act (s eid) (b e.u)) (x eid) = b e.v`
    rw [← hStepEq]
    cases (x eid) <;> cases (F3.act (s eid) (b e.u)) <;> rfl

end Non2LC3SphereCert
