/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert.TwoLC

namespace Non2LC3SphereCert

/-- Purely combinatorial `F_3` non-2-LC obstruction certificate for a dual complex `C`. -/
structure F3Cert (C : DualComplex) where
  /-- Link-distance budget `B` (number of marked dual edges / base tetrahedra). -/
  B : Nat
  /-- Number of linearly independent `T_ref`-normalized `F_3` cocycle basis vectors (`B < k`). -/
  k : Nat
  /-- Strict dimension excess `B < k`. -/
  hk : B < k
  /-- Dual-edge sign assignment `s_e ∈ {+1, -1}`. -/
  s : Nat → Sign
  /-- Reference spanning tree `T_ref` parent pointer `(parentTet, parentEdgeId)` for `t > 0`. -/
  trefParent : Nat → Nat × Nat
  /-- Reference spanning tree BFS depth from root `0`. -/
  trefDepth : Nat → Nat
  /-- Marked triples `(mv, mT, me)` for `a : Fin B`. -/
  marked : Fin B → Nat × Nat × Nat
  /-- Local parallel sign potential `q w t` at vertex `w` and tetrahedron `t`. -/
  q : Nat → Nat → Sign
  /-- Local corner potential `y j w t ∈ F_3` for basis index `j : Fin k`, vertex `w`, tet `t`. -/
  y : Fin k → Nat → Nat → F3
  /-- Pivot dual-edge indices `piv i` (`i : Fin k`) witnessing `k × k` identity submatrix. -/
  piv : Fin k → Nat

/-- Dual edge `eid` is marked at vertex `w` by certificate `cert`. -/
def F3Cert.isMarkedAt {C : DualComplex} (cert : F3Cert C) (w eid : Nat) : Prop :=
  ∃ a : Fin cert.B, (cert.marked a).1 = w ∧ (cert.marked a).2.2 = eid

/-- Cocycle value `x^{(j)}_e := y^{(j)}(e.a, e.v) - s_e · y^{(j)}(e.a, e.u)` on dual edge `eid`. -/
def F3Cert.cocycle {C : DualComplex} (cert : F3Cert C) (j : Fin cert.k) (eid : Nat) : F3 :=
  match C.edges[eid]? with
  | none => F3.z0
  | some e => F3.sub (cert.y j e.a e.v) (F3.act (cert.s eid) (cert.y j e.a e.u))

/-- Complete finite validity conditions for `F3Cert C` (zero topology axioms). -/
structure ValidF3Cert (C : DualComplex) (cert : F3Cert C) : Prop where
  /-- Every dual edge has valid tetrahedron endpoints `< C.numTets`. -/
  edgeBounds : ∀ (eid : Nat) (e : DualEdge), C.edges[eid]? = some e → e.u < C.numTets ∧ e.v < C.numTets
  /-- Reference tree `T_ref` connects every tetrahedron `t < C.numTets` to root `0`. -/
  trefValid : ∀ t, 0 < t → t < C.numTets →
    let p := (cert.trefParent t).1
    let eid := (cert.trefParent t).2
    ∃ e, C.edges[eid]? = some e ∧
      p < C.numTets ∧
      cert.trefDepth p < cert.trefDepth t ∧
      ((e.u = p ∧ e.v = t) ∨ (e.u = t ∧ e.v = p))
  /-- Every marked triple `(mv, mT, me)` has `mT` an endpoint of `me` and `mv ∈ tri(me)`. -/
  markedValid : ∀ a : Fin cert.B,
    let m := cert.marked a
    ∃ e, C.edges[m.2.2]? = some e ∧
      e.contains m.1 ∧
      (m.2.1 = e.u ∨ m.2.1 = e.v)
  /-- On every unmarked dual edge at vertex `w`, `q(w, e.v) = q(w, e.u) * s_e`. -/
  qValid : ∀ (eid : Nat) (e : DualEdge), C.edges[eid]? = some e →
    ∀ w, e.contains w → ¬ cert.isMarkedAt w eid →
      cert.q w e.v = Sign.mul (cert.q w e.u) (cert.s eid)
  /-- Local corner potential consistency: all three corners of `e` yield the same cocycle `x^{(j)}_e`. -/
  yConsistent : ∀ (j : Fin cert.k) (eid : Nat) (e : DualEdge), C.edges[eid]? = some e →
    ∀ w, e.contains w →
      F3.sub (cert.y j w e.v) (F3.act (cert.s eid) (cert.y j w e.u)) = cert.cocycle j eid
  /-- Reference-tree normalization: every basis cocycle vanishes on every edge of `T_ref`. -/
  trefNorm : ∀ (j : Fin cert.k) (t : Nat), 0 < t → t < C.numTets →
    cert.cocycle j (cert.trefParent t).2 = F3.z0
  /-- Pivot identity: the `k × k` submatrix `(x^{(j)}_{piv_i})` is the identity matrix over `F_3`. -/
  pivValid : ∀ i : Fin cert.k, cert.piv i < C.edges.length
  pivId : ∀ (i j : Fin cert.k),
    cert.cocycle j (cert.piv i) = if i = j then F3.z1 else F3.z0

/-- Linear combination of cocycles `x(c)_e = ∑_j c_j · x^{(j)}_e`. -/
def linCocycle {C : DualComplex} (cert : F3Cert C) (c : Fin cert.k → F3) (eid : Nat) : F3 :=
  F3.sumFin (fun j => F3.mul (c j) (cert.cocycle j eid))

/-- Linear combination of local corner potentials `y(c)_{w, t} = ∑_j c_j · y^{(j)}_{w, t}`. -/
def linPotential {C : DualComplex} (cert : F3Cert C) (c : Fin cert.k → F3) (w t : Nat) : F3 :=
  F3.sumFin (fun j => F3.mul (c j) (cert.y j w t))

/-- Gauge-shifted cocycle `x'(c, b)_e = x(c)_e + b(e.v) - s_e · b(e.u)`. -/
def shiftedCocycle {C : DualComplex} (cert : F3Cert C) (c : Fin cert.k → F3)
    (b : Nat → F3) (eid : Nat) : F3 :=
  match C.edges[eid]? with
  | none => F3.z0
  | some e => F3.add (linCocycle cert c eid) (F3.sub (b e.v) (F3.act (cert.s eid) (b e.u)))

/-- Gauge-shifted local corner potential `y'(c, b)_{w, t} = y(c)_{w, t} + b(t)`. -/
def shiftedPotential {C : DualComplex} (cert : F3Cert C) (c : Fin cert.k → F3)
    (b : Nat → F3) (w t : Nat) : F3 :=
  F3.add (linPotential cert c w t) (b t)

/-- Shifted cocycle equals the signed difference of shifted local potentials at every `w ∈ tri(e)`. -/
theorem shiftedCocycle_eq_local_diff {C : DualComplex} {cert : F3Cert C}
    (hvalid : ValidF3Cert C cert) (c : Fin cert.k → F3) (b : Nat → F3)
    {eid : Nat} {e : DualEdge} (hE : C.edges[eid]? = some e) {w : Nat} (hw : e.contains w) :
    shiftedCocycle cert c b eid =
      F3.sub (shiftedPotential cert c b w e.v) (F3.act (cert.s eid) (shiftedPotential cert c b w e.u)) := by
  have hlin : linCocycle cert c eid =
      F3.sub (linPotential cert c w e.v) (F3.act (cert.s eid) (linPotential cert c w e.u)) := by
    unfold linCocycle linPotential
    rw [F3.sumFin_act, ← F3.sumFin_sub]
    congr 1
    funext j
    have hy := hvalid.yConsistent j eid e hE w hw
    rw [← hy, F3.act_mul_right]
    unfold F3.sub
    rw [F3.mul_add, F3.mul_neg]
  unfold shiftedCocycle shiftedPotential
  rw [hE, hlin, F3.act_add, F3.sub_add_sub_comm]

/-- Key local-transport lemma along any path in `G_S(w)` where `shiftedCocycle = 0`:
either BOTH endpoints have `y' = 0`, OR the path crosses no marked edge and `q` tracks the sign! -/
theorem local_reach_transport {C : DualComplex} {cert : F3Cert C}
    (hvalid : ValidF3Cert C cert) (c : Fin cert.k → F3) (b : Nat → F3)
    (S : Nat → Prop) (w : Nat)
    (hSZero : ∀ eid, S eid → shiftedCocycle cert c b eid = F3.z0)
    (hMarkZero : ∀ a : Fin cert.B, (cert.marked a).1 = w →
      shiftedPotential cert c b w (cert.marked a).2.1 = F3.z0)
    {t₁ t₂ : Nat} (hR : LocalReach C S w t₁ t₂) :
    (shiftedPotential cert c b w t₁ = F3.z0 ∧ shiftedPotential cert c b w t₂ = F3.z0) ∨
    (∃ σ : Sign,
      shiftedPotential cert c b w t₂ = F3.act σ (shiftedPotential cert c b w t₁) ∧
      cert.q w t₂ = Sign.mul (cert.q w t₁) σ) := by
  induction hR with
  | refl t =>
    exact Or.inr ⟨Sign.pos, by rw [F3.act_pos], by rw [Sign.mul_pos]⟩
  | @step_fwd eid e t hS hE hw _ ih =>
    have hDiff0 : F3.sub (shiftedPotential cert c b w e.v)
        (F3.act (cert.s eid) (shiftedPotential cert c b w e.u)) = F3.z0 := by
      rw [← shiftedCocycle_eq_local_diff hvalid c b hE hw]
      exact hSZero eid hS
    have hStepY : shiftedPotential cert c b w e.v =
        F3.act (cert.s eid) (shiftedPotential cert c b w e.u) :=
      (F3.sub_eq_zero_iff _ _).mp hDiff0
    have hZeroEquiv : shiftedPotential cert c b w e.v = F3.z0 ↔
        shiftedPotential cert c b w e.u = F3.z0 := by
      rw [hStepY, F3.act_eq_zero_iff]
    cases ih with
    | inl hZ =>
      exact Or.inl ⟨hZeroEquiv.mp hZ.1, hZ.2⟩
    | inr hSig =>
      rcases hSig with ⟨σ, hY, hQ⟩
      by_cases hM : cert.isMarkedAt w eid
      · rcases hM with ⟨a, haW, haE⟩
        rcases hvalid.markedValid a with ⟨e', hE', _, hEnd⟩
        have heq : e' = e := by
          rw [haE] at hE'
          rw [hE] at hE'
          exact (Option.some.inj hE').symm
        rw [heq] at hEnd
        have hMZ : shiftedPotential cert c b w (cert.marked a).2.1 = F3.z0 := hMarkZero a haW
        have hZu : shiftedPotential cert c b w e.u = F3.z0 := by
          cases hEnd with
          | inl hu => rw [← hu]; exact hMZ
          | inr hv => exact hZeroEquiv.mp (by rw [← hv]; exact hMZ)
        have hZv : shiftedPotential cert c b w e.v = F3.z0 := hZeroEquiv.mpr hZu
        have hZt : shiftedPotential cert c b w t = F3.z0 := by
          rw [hY, hZv, F3.act_zero]
        exact Or.inl ⟨hZu, hZt⟩
      · have hQe : cert.q w e.v = Sign.mul (cert.q w e.u) (cert.s eid) :=
          hvalid.qValid eid e hE w hw hM
        refine Or.inr ⟨Sign.mul (cert.s eid) σ, ?_, ?_⟩
        · rw [hY, hStepY, ← F3.act_mul, Sign.mul_comm σ (cert.s eid)]
        · rw [hQ, hQe, Sign.mul_assoc]
  | @step_bwd eid e t hS hE hw _ ih =>
    have hDiff0 : F3.sub (shiftedPotential cert c b w e.v)
        (F3.act (cert.s eid) (shiftedPotential cert c b w e.u)) = F3.z0 := by
      rw [← shiftedCocycle_eq_local_diff hvalid c b hE hw]
      exact hSZero eid hS
    have hStepY' : shiftedPotential cert c b w e.v =
        F3.act (cert.s eid) (shiftedPotential cert c b w e.u) :=
      (F3.sub_eq_zero_iff _ _).mp hDiff0
    have hStepY : shiftedPotential cert c b w e.u =
        F3.act (cert.s eid) (shiftedPotential cert c b w e.v) := by
      rw [hStepY', F3.act_involutive]
    have hZeroEquiv : shiftedPotential cert c b w e.u = F3.z0 ↔
        shiftedPotential cert c b w e.v = F3.z0 := by
      rw [hStepY, F3.act_eq_zero_iff]
    cases ih with
    | inl hZ =>
      exact Or.inl ⟨hZeroEquiv.mp hZ.1, hZ.2⟩
    | inr hSig =>
      rcases hSig with ⟨σ, hY, hQ⟩
      by_cases hM : cert.isMarkedAt w eid
      · rcases hM with ⟨a, haW, haE⟩
        rcases hvalid.markedValid a with ⟨e', hE', _, hEnd⟩
        have heq : e' = e := by
          rw [haE] at hE'
          rw [hE] at hE'
          exact (Option.some.inj hE').symm
        rw [heq] at hEnd
        have hMZ : shiftedPotential cert c b w (cert.marked a).2.1 = F3.z0 := hMarkZero a haW
        have hZv : shiftedPotential cert c b w e.v = F3.z0 := by
          cases hEnd with
          | inl hu => exact hZeroEquiv.mp (by rw [← hu]; exact hMZ)
          | inr hv => rw [← hv]; exact hMZ
        have hZu : shiftedPotential cert c b w e.u = F3.z0 := hZeroEquiv.mpr hZv
        have hZt : shiftedPotential cert c b w t = F3.z0 := by
          rw [hY, hZu, F3.act_zero]
        exact Or.inl ⟨hZv, hZt⟩
      · have hQe : cert.q w e.v = Sign.mul (cert.q w e.u) (cert.s eid) :=
          hvalid.qValid eid e hE w hw hM
        have hQeInv : cert.q w e.u = Sign.mul (cert.q w e.v) (cert.s eid) := by
          rw [hQe, Sign.mul_assoc, Sign.mul_self, Sign.mul_pos]
        refine Or.inr ⟨Sign.mul (cert.s eid) σ, ?_, ?_⟩
        · rw [hY, hStepY, ← F3.act_mul, Sign.mul_comm σ (cert.s eid)]
        · rw [hQ, hQeInv, Sign.mul_assoc]

/-- Induction step: if `shiftedCocycle = 0` on `S` and `shiftedPotential = 0` at all `B` marked
pairs, then any legal 2-LC gluing `eid` also satisfies `shiftedCocycle = 0`! -/
theorem legal_preserves_shifted_zero {C : DualComplex} {cert : F3Cert C}
    (hvalid : ValidF3Cert C cert) (c : Fin cert.k → F3) (b : Nat → F3)
    {S : Nat → Prop} {eid : Nat}
    (hSZero : ∀ i, S i → shiftedCocycle cert c b i = F3.z0)
    (hMarkZero : ∀ a : Fin cert.B,
      shiftedPotential cert c b (cert.marked a).1 (cert.marked a).2.1 = F3.z0)
    (hLegal : LegalGluing C S eid) :
    shiftedCocycle cert c b eid = F3.z0 := by
  rcases hLegal with ⟨e, hE, w, hw, hR⟩
  rw [shiftedCocycle_eq_local_diff hvalid c b hE hw]
  have hMW : ∀ a : Fin cert.B, (cert.marked a).1 = w →
      shiftedPotential cert c b w (cert.marked a).2.1 = F3.z0 := by
    intro a haW
    rw [← haW]
    exact hMarkZero a
  rcases local_reach_transport hvalid c b S w hSZero hMW hR with hZ | hSig
  · rw [hZ.1, hZ.2, F3.act_zero, F3.sub_self]
  · rcases hSig with ⟨σ, hY, hQ⟩
    by_cases hM : cert.isMarkedAt w eid
    · rcases hM with ⟨a, haW, haE⟩
      rcases hvalid.markedValid a with ⟨e', hE', _, hEnd⟩
      have heq : e' = e := by
        rw [haE] at hE'
        rw [hE] at hE'
        exact (Option.some.inj hE').symm
      rw [heq] at hEnd
      have hMZ : shiftedPotential cert c b w (cert.marked a).2.1 = F3.z0 := hMW a haW
      cases hEnd with
      | inl hu =>
        have hZu : shiftedPotential cert c b w e.u = F3.z0 := by rw [← hu]; exact hMZ
        have hZv : shiftedPotential cert c b w e.v = F3.z0 := by rw [hY, hZu, F3.act_zero]
        rw [hZu, hZv, F3.act_zero, F3.sub_self]
      | inr hv =>
        have hZv : shiftedPotential cert c b w e.v = F3.z0 := by rw [← hv]; exact hMZ
        have hZu : shiftedPotential cert c b w e.u = F3.z0 := by
          rw [hY] at hZv
          exact (F3.act_eq_zero_iff σ _).mp hZv
        rw [hZu, hZv, F3.act_zero, F3.sub_self]
    · have hQe : cert.q w e.v = Sign.mul (cert.q w e.u) (cert.s eid) :=
        hvalid.qValid eid e hE w hw hM
      have hSigEq : σ = cert.s eid := Sign.mul_left_cancel (hQ.symm.trans hQe)
      rw [hY, hSigEq, F3.sub_self]

/-- Propagate `b t = 0` from root `0` along `T_ref` by strong induction on `trefDepth`. -/
theorem b_zero_on_tref {C : DualComplex} {cert : F3Cert C}
    (hvalid : ValidF3Cert C cert) (c : Fin cert.k → F3) (b : Nat → F3)
    (hb0 : b 0 = F3.z0)
    (hAllZero : ∀ eid, eid < C.edges.length → shiftedCocycle cert c b eid = F3.z0) :
    ∀ (d t : Nat), t < C.numTets → cert.trefDepth t ≤ d → b t = F3.z0 := by
  intro d
  induction d with
  | zero =>
    intro t ht hdep
    cases t with
    | zero => exact hb0
    | succ t' =>
      rcases hvalid.trefValid (t' + 1) (Nat.succ_pos _) ht with ⟨e, _, _, hlt, _⟩
      omega
  | succ k ih =>
    intro t ht hdep
    cases t with
    | zero => exact hb0
    | succ t' =>
      rcases hvalid.trefValid (t' + 1) (Nat.succ_pos _) ht with ⟨e, hE, hpLt, hpDep, hEnds⟩
      have hbp : b (cert.trefParent (t' + 1)).1 = F3.z0 :=
        ih (cert.trefParent (t' + 1)).1 hpLt (by omega)
      have heidLt : (cert.trefParent (t' + 1)).2 < C.edges.length := by
        apply Classical.byContradiction
        intro hge
        have hnone : C.edges[(cert.trefParent (t' + 1)).2]? = none :=
          List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hE
        cases hE
      have hShift0 : shiftedCocycle cert c b (cert.trefParent (t' + 1)).2 = F3.z0 :=
        hAllZero _ heidLt
      have hLin0 : linCocycle cert c (cert.trefParent (t' + 1)).2 = F3.z0 := by
        unfold linCocycle
        have hfun : (fun j : Fin cert.k =>
            F3.mul (c j) (cert.cocycle j (cert.trefParent (t' + 1)).2)) =
            (fun _ => F3.z0) := by
          funext j
          rw [hvalid.trefNorm j (t' + 1) (Nat.succ_pos _) ht, F3.mul_zero]
        rw [hfun, F3.sumFin_zero]
      unfold shiftedCocycle at hShift0
      rw [hE, hLin0] at hShift0
      simp only [] at hShift0
      rw [F3.zero_add] at hShift0
      have hbv : b e.v = F3.act (cert.s (cert.trefParent (t' + 1)).2) (b e.u) :=
        (F3.sub_eq_zero_iff _ _).mp hShift0
      cases hEnds with
      | inl h1 =>
        rw [← h1.2, hbv, h1.1, hbp, F3.act_zero]
      | inr h2 =>
        rw [h2.1, h2.2, hbp] at hbv
        exact (F3.act_eq_zero_iff _ _).mp hbv.symm

/-- **HEADLINE OBSTRUCTION THEOREM (Theorem 1.2, Zero Topology Axioms):**
Any finite dual complex admitting a valid purely combinatorial `F_3` certificate with `B < k`
is unconditionally NOT 2-LC (not Mogami)! -/
theorem not_is2LC_of_f3_certificate (C : DualComplex) (cert : F3Cert C)
    (hvalid : ValidF3Cert C cert) (hPos : 0 < C.numTets) : ¬ Is2LC C := by
  intro h2LC
  rcases h2LC with ⟨T, hTree, S_all, hReachAll, hCovers⟩
  -- For every coefficient vector `c : Fin k → F3`, choose a `T`-gauge potential `b_of c` with `b_of c 0 = z0`.
  have hGauge : ∀ c : Fin cert.k → F3,
      ∃ b : Nat → F3,
        b 0 = F3.z0 ∧
        ∀ eid e, T eid → C.edges[eid]? = some e →
          shiftedCocycle cert c b eid = F3.z0 := by
    intro c
    rcases tree_gauge_exists hTree hPos hvalid.edgeBounds cert.s (linCocycle cert c) with ⟨b, hb0, hbT⟩
    refine ⟨b, hb0, ?_⟩
    intro eid e hT hE
    unfold shiftedCocycle
    rw [hE]
    exact hbT eid e hT hE
  let bOf : (Fin cert.k → F3) → (Nat → F3) := fun c => Classical.choose (hGauge c)
  have hb0 : ∀ c, bOf c 0 = F3.z0 := fun c => (Classical.choose_spec (hGauge c)).1
  have hbT : ∀ c eid e, T eid → C.edges[eid]? = some e →
      shiftedCocycle cert c (bOf c) eid = F3.z0 :=
    fun c => (Classical.choose_spec (hGauge c)).2
  -- Map `c ↦ (y'(c, bOf c)_{mv_a, mT_a})_{a < B}` from `F_3^k` to `F_3^B`.
  let evalMarked : (Fin cert.k → F3) → (Fin cert.B → F3) :=
    fun c a => shiftedPotential cert c (bOf c) (cert.marked a).1 (cert.marked a).2.1
  -- By finite pigeonhole (`B < k`), two distinct vectors `c₁ ≠ c₂` collide!
  rcases f3_pigeonhole cert.hk evalMarked with ⟨c₁, c₂, hne, hcoll⟩
  let cStar : Fin cert.k → F3 := fun j => F3.sub (c₁ j) (c₂ j)
  let bStar : Nat → F3 := fun t => F3.sub (bOf c₁ t) (bOf c₂ t)
  -- Linearity of `linCocycle`, `linPotential`, `shiftedCocycle`, and `shiftedPotential`:
  have hLinSub : ∀ eid, linCocycle cert cStar eid =
      F3.sub (linCocycle cert c₁ eid) (linCocycle cert c₂ eid) := by
    intro eid
    unfold linCocycle cStar
    rw [← F3.sumFin_sub]
    congr 1
    funext j
    exact F3.sub_mul (c₁ j) (c₂ j) (cert.cocycle j eid)
  have hPotSub : ∀ w t, linPotential cert cStar w t =
      F3.sub (linPotential cert c₁ w t) (linPotential cert c₂ w t) := by
    intro w t
    unfold linPotential cStar
    rw [← F3.sumFin_sub]
    congr 1
    funext j
    exact F3.sub_mul (c₁ j) (c₂ j) (cert.y j w t)
  have hShiftSub : ∀ eid, shiftedCocycle cert cStar bStar eid =
      F3.sub (shiftedCocycle cert c₁ (bOf c₁) eid) (shiftedCocycle cert c₂ (bOf c₂) eid) := by
    intro eid
    unfold shiftedCocycle bStar
    cases hE : C.edges[eid]? with
    | none => rfl
    | some e =>
      simp only []
      rw [hLinSub eid, F3.act_sub, F3.sub_sub_sub_comm, F3.sub_add_sub_comm]
  have hShiftPotSub : ∀ w t, shiftedPotential cert cStar bStar w t =
      F3.sub (shiftedPotential cert c₁ (bOf c₁) w t) (shiftedPotential cert c₂ (bOf c₂) w t) := by
    intro w t
    unfold shiftedPotential bStar
    rw [hPotSub w t, F3.sub_add_sub_comm]
  -- 1. `bStar 0 = z0`
  have hbStar0 : bStar 0 = F3.z0 := by
    unfold bStar
    rw [hb0 c₁, hb0 c₂, F3.sub_self]
  -- 2. `shiftedCocycle cStar bStar = 0` on every edge of `T`
  have hTZero : ∀ eid, T eid → shiftedCocycle cert cStar bStar eid = F3.z0 := by
    intro eid hT
    have hlt := hTree.valid eid hT
    rcases List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩ with hE
    rw [hShiftSub eid, hbT c₁ eid _ hT hE, hbT c₂ eid _ hT hE, F3.sub_self]
  -- 3. `shiftedPotential cStar bStar = 0` at every marked pair `a : Fin B`
  have hMarkZero : ∀ a : Fin cert.B,
      shiftedPotential cert cStar bStar (cert.marked a).1 (cert.marked a).2.1 = F3.z0 := by
    intro a
    rw [hShiftPotSub]
    have ha : evalMarked c₁ a = evalMarked c₂ a := congrFun hcoll a
    exact (F3.sub_eq_zero_iff _ _).mpr ha
  -- 4. Induction along the legal gluing sequence: `shiftedCocycle cStar bStar = 0` on `S_all`!
  have hSAllZero : ∀ eid, S_all eid → shiftedCocycle cert cStar bStar eid = F3.z0 := by
    clear hCovers
    induction hReachAll with
    | base => exact hTZero
    | step _ hLegal ih =>
      intro eid hi
      cases hi with
      | inl hEq =>
        subst hEq
        exact legal_preserves_shifted_zero hvalid cStar bStar ih hMarkZero hLegal
      | inr hOld => exact ih eid hOld
  have hAllZero : ∀ eid, eid < C.edges.length → shiftedCocycle cert cStar bStar eid = F3.z0 :=
    fun eid hlt => hSAllZero eid (hCovers eid hlt)
  -- 5. Propagation along `T_ref` forces `bStar t = 0` for all `t < C.numTets`!
  have hbStarAll : ∀ t, t < C.numTets → bStar t = F3.z0 :=
    fun t ht => b_zero_on_tref hvalid cStar bStar hbStar0 hAllZero (cert.trefDepth t) t ht (Nat.le_refl _)
  -- 6. Therefore `linCocycle cert cStar eid = 0` for ALL `eid < C.edges.length`!
  have hLinAllZero : ∀ eid, eid < C.edges.length → linCocycle cert cStar eid = F3.z0 := by
    intro eid hlt
    have hZ := hAllZero eid hlt
    have hE : C.edges[eid]? = some C.edges[eid] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
    rcases hvalid.edgeBounds eid C.edges[eid] hE with ⟨hu, hv⟩
    unfold shiftedCocycle at hZ
    rw [hE] at hZ
    simp only [] at hZ
    rw [hbStarAll _ hu, hbStarAll _ hv, F3.act_zero, F3.sub_self, F3.add_zero] at hZ
    exact hZ
  -- 7. Evaluating at pivot edge `piv i` forces `cStar i = 0`, contradicting `c₁ ≠ c₂`!
  apply hne
  funext i
  have hPiv0 : linCocycle cert cStar (cert.piv i) = F3.z0 :=
    hLinAllZero (cert.piv i) (hvalid.pivValid i)
  have hEval : linCocycle cert cStar (cert.piv i) = cStar i := by
    unfold linCocycle
    have hfun : (fun j : Fin cert.k => F3.mul (cStar j) (cert.cocycle j (cert.piv i))) =
        (fun j : Fin cert.k => F3.mul (cStar j) (if i = j then F3.z1 else F3.z0)) := by
      funext j
      rw [hvalid.pivId i j]
    rw [hfun, F3.sumFin_delta]
  rw [hEval] at hPiv0
  exact (F3.sub_eq_zero_iff (c₁ i) (c₂ i)).mp hPiv0

end Non2LC3SphereCert
