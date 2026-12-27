/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

namespace Non2LC3SphereCert

/-- Elements of the finite field `F_3 = Z / 3Z`. -/
inductive F3 where
  | z0
  | z1
  | z2
  deriving DecidableEq, Repr

/-- Elements of the multiplicative sign group `{+1, -1}`. -/
inductive Sign where
  | pos
  | neg
  deriving DecidableEq, Repr


namespace Sign

def mul : Sign → Sign → Sign
  | pos, s => s
  | neg, pos => neg
  | neg, neg => pos

def ofBool (b : Bool) : Sign :=
  if b then neg else pos

theorem mul_comm (a b : Sign) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Sign) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_self (a : Sign) : mul a a = pos := by
  cases a <;> rfl

theorem pos_mul (a : Sign) : mul pos a = a := by
  cases a <;> rfl

theorem mul_pos (a : Sign) : mul a pos = a := by
  cases a <;> rfl

theorem mul_left_cancel {a b c : Sign} (h : mul a b = mul a c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

theorem mul_right_cancel {a b c : Sign} (h : mul a c = mul b c) : a = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

end Sign

namespace F3

def add : F3 → F3 → F3
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : F3) : F3 := add a (neg b)

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | z2, z2 => z1

def act : Sign → F3 → F3
  | Sign.pos, x => x
  | Sign.neg, x => neg x

def toNat : F3 → Nat
  | z0 => 0
  | z1 => 1
  | z2 => 2

theorem toNat_lt_three (a : F3) : a.toNat < 3 := by cases a <;> decide

def ofNatMod3 (n : Nat) : F3 :=
  match n % 3 with
  | 0 => z0
  | 1 => z1
  | _ => z2

theorem add_comm (a b : F3) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : F3) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem zero_add (a : F3) : add z0 a = a := by
  cases a <;> rfl

theorem add_zero (a : F3) : add a z0 = a := by
  cases a <;> rfl

theorem add_neg (a : F3) : add a (neg a) = z0 := by
  cases a <;> rfl

theorem sub_self (a : F3) : sub a a = z0 := by
  cases a <;> rfl

theorem sub_eq_zero_iff (a b : F3) : sub a b = z0 ↔ a = b := by
  cases a <;> cases b <;> simp [sub, add, neg]

theorem add_sub_cancel (a b : F3) : sub (add a b) b = a := by
  cases a <;> cases b <;> rfl

theorem sub_add_cancel (a b : F3) : add (sub a b) b = a := by
  cases a <;> cases b <;> rfl

theorem neg_add (a b : F3) : neg (add a b) = add (neg a) (neg b) := by
  cases a <;> cases b <;> rfl

theorem neg_neg (a : F3) : neg (neg a) = a := by
  cases a <;> rfl

theorem mul_zero (a : F3) : mul a z0 = z0 := by
  cases a <;> rfl

theorem zero_mul (a : F3) : mul z0 a = z0 := by
  cases a <;> rfl

theorem mul_one (a : F3) : mul a z1 = a := by
  cases a <;> rfl

theorem one_mul (a : F3) : mul z1 a = a := by
  cases a <;> rfl

theorem mul_add (a b c : F3) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_mul (a b c : F3) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sub_mul (a b c : F3) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_neg (a b : F3) : mul a (neg b) = neg (mul a b) := by
  cases a <;> cases b <;> rfl

theorem act_pos (a : F3) : act Sign.pos a = a := rfl

theorem act_neg (a : F3) : act Sign.neg a = neg a := rfl

theorem act_mul (s t : Sign) (a : F3) : act (Sign.mul s t) a = act s (act t a) := by
  cases s <;> cases t <;> cases a <;> rfl

theorem act_involutive (s : Sign) (a : F3) : act s (act s a) = a := by
  cases s <;> cases a <;> rfl

theorem act_zero (s : Sign) : act s z0 = z0 := by
  cases s <;> rfl

theorem act_add (s : Sign) (a b : F3) : act s (add a b) = add (act s a) (act s b) := by
  cases s <;> cases a <;> cases b <;> rfl

theorem act_sub (s : Sign) (a b : F3) : act s (sub a b) = sub (act s a) (act s b) := by
  cases s <;> cases a <;> cases b <;> rfl

theorem act_mul_right (s : Sign) (c a : F3) : act s (mul c a) = mul c (act s a) := by
  cases s <;> cases c <;> cases a <;> rfl

theorem act_eq_zero_iff (s : Sign) (a : F3) : act s a = z0 ↔ a = z0 := by
  cases s <;> cases a <;> simp [act, neg]

theorem sub_act_swap (s : Sign) (a b : F3) :
    sub a (act s b) = z0 ↔ sub b (act s a) = z0 := by
  cases s <;> cases a <;> cases b <;> simp [sub, add, neg, act]

theorem sub_add_sub_comm (a b c d : F3) :
    sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sub_sub_sub_comm (a b c d : F3) :
    sub (sub a b) (sub c d) = sub (sub a c) (sub b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `F3`. -/
def sumFin : {n : Nat} → (Fin n → F3) → F3
  | 0, _ => z0
  | _ + 1, f => add (sumFin (fun i => f i.castSucc)) (f (Fin.last _))

theorem sumFin_zero {n : Nat} : sumFin (fun (_ : Fin n) => z0) = z0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih, add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → F3) :
    sumFin (fun i => add (f i) (g i)) = add (sumFin f) (sumFin g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumFin (fun i => g i.castSucc)) (f (Fin.last k)), add_assoc]

theorem sumFin_sub {n : Nat} (f g : Fin n → F3) :
    sumFin (fun i => sub (f i) (g i)) = sub (sumFin f) (sumFin g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    exact (sub_add_sub_comm _ _ _ _).symm

theorem sumFin_act {n : Nat} (s : Sign) (f : Fin n → F3) :
    act s (sumFin f) = sumFin (fun i => act s (f i)) := by
  induction n with
  | zero => exact act_zero s
  | succ k ih =>
    simp only [sumFin, act_add, ih]

theorem sumFin_delta {n : Nat} (c : Fin n → F3) (idx : Fin n) :
    sumFin (fun j => mul (c j) (if idx = j then z1 else z0)) = c idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [sumFin]
    by_cases hlast : idx = Fin.last k
    · subst hlast
      have hprev : (fun i : Fin k => mul (c i.castSucc) (if Fin.last k = i.castSucc then z1 else z0)) =
          (fun _ => z0) := by
        funext i
        have hne : Fin.last k ≠ i.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv
          exact Nat.ne_of_gt i.isLt hv
        simp [hne, mul_zero]
      rw [hprev, sumFin_zero, zero_add]
      simp [mul_one]
    · have hlt : idx.val < k := by
        have := idx.isLt
        have hne : idx.val ≠ k := by
          intro hv
          apply hlast
          exact Fin.ext hv
        omega
      let idx' : Fin k := ⟨idx.val, hlt⟩
      have hidx : idx = idx'.castSucc := Fin.ext rfl
      have hlast_ne : idx ≠ Fin.last k := hlast
      have hprev : (fun i : Fin k => mul (c i.castSucc) (if idx = i.castSucc then z1 else z0)) =
          (fun i : Fin k => mul (c i.castSucc) (if idx' = i then z1 else z0)) := by
        funext i
        have hiff : (idx = i.castSucc) ↔ (idx' = i) := by
          constructor
          · intro h; exact Fin.ext (by simpa [idx'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [idx'] using congrArg Fin.val h)
        by_cases h : idx' = i
        · have h' : idx = i.castSucc := hiff.mpr h
          simp [h, h']
        · have h' : idx ≠ i.castSucc := fun hc => h (hiff.mp hc)
          simp [h, h']
      rw [hprev, ih (fun i => c i.castSucc) idx']
      simp [hlast_ne, mul_zero, add_zero]
      rw [hidx]

end F3

/-! ### Finite Pigeonhole Principle for `Fin k → F3` -/

/-- Auxiliary finite pigeonhole on `Fin m → Fin n` when `n < m`. -/
theorem fin_pigeonhole {m n : Nat} (h : n < m) (f : Fin m → Fin n) :
    ∃ x y : Fin m, x ≠ y ∧ f x = f y := by
  induction n generalizing m with
  | zero =>
    have x0 : Fin m := ⟨0, h⟩
    exact Fin.elim0 (f x0)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hk : k < m' := by omega
      -- Either two distinct inputs map to `Fin.last k`, or at most one does.
      by_cases hhit : ∃ a : Fin (m' + 1), f a = Fin.last k
      · rcases hhit with ⟨a, ha⟩
        by_cases hhit2 : ∃ b : Fin (m' + 1), b ≠ a ∧ f b = Fin.last k
        · rcases hhit2 with ⟨b, hba, hb⟩
          exact ⟨b, a, hba, hb.trans ha.symm⟩
        · -- Map `Fin m'` into `Fin (m' + 1)` avoiding `a`
          let skipA : Fin m' → Fin (m' + 1) := fun i =>
            if hi : i.val < a.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          have hskip_ne_a : ∀ i : Fin m', skipA i ≠ a := by
            intro i hEq
            have hv := congrArg Fin.val hEq
            by_cases hi : i.val < a.val
            · simp [skipA, hi] at hv; omega
            · simp [skipA, hi] at hv; omega
          have hskip_inj : ∀ i j : Fin m', skipA i = skipA j → i = j := by
            intro i j hEq
            have hv := congrArg Fin.val hEq
            by_cases hi : i.val < a.val <;> by_cases hj : j.val < a.val
            · simp [skipA, hi, hj] at hv; exact Fin.ext hv
            · simp [skipA, hi, hj] at hv; omega
            · simp [skipA, hi, hj] at hv; omega
            · simp [skipA, hi, hj] at hv; exact Fin.ext (by omega)
          let g : Fin m' → Fin k := fun i =>
            ⟨(f (skipA i)).val, by
              have hlt := (f (skipA i)).isLt
              have hne : f (skipA i) ≠ Fin.last k := by
                intro hEq
                exact hhit2 ⟨skipA i, hskip_ne_a i, hEq⟩
              have hvalne : (f (skipA i)).val ≠ k := fun hv => hne (Fin.ext hv)
              omega⟩
          rcases ih hk g with ⟨i, j, hij, hgij⟩
          refine ⟨skipA i, skipA j, fun hEq => hij (hskip_inj i j hEq), ?_⟩
          exact Fin.ext (by simpa [g] using congrArg Fin.val hgij)
      · -- No input maps to `Fin.last k`; restrict codomain to `Fin k` directly!
        let g : Fin m' → Fin k := fun i =>
          ⟨(f i.castSucc).val, by
            have hlt := (f i.castSucc).isLt
            have hne : f i.castSucc ≠ Fin.last k := fun hEq => hhit ⟨i.castSucc, hEq⟩
            have hvalne : (f i.castSucc).val ≠ k := fun hv => hne (Fin.ext hv)
            omega⟩
        rcases ih hk g with ⟨i, j, hij, hgij⟩
        refine ⟨i.castSucc, j.castSucc, fun hEq => hij (Fin.ext (by simpa using congrArg Fin.val hEq)), ?_⟩
        exact Fin.ext (by simpa [g] using congrArg Fin.val hgij)

/-- Base-3 encoding of `Fin n → F3` as `Fin (3 ^ n)`. -/
def encodeF3Vec : {n : Nat} → (Fin n → F3) → Fin (3 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, v =>
    let rest := encodeF3Vec (fun i : Fin k => v i.castSucc)
    let d := (v (Fin.last k)).toNat
    ⟨rest.val * 3 + d, by
      have hr : rest.val < 3 ^ k := rest.isLt
      have hd : d < 3 := F3.toNat_lt_three _
      have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
      omega⟩

/-- Base-3 decoding of `Fin (3 ^ n)` back to `Fin n → F3`. -/
def decodeF3Vec : {n : Nat} → Fin (3 ^ n) → (Fin n → F3)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x =>
    let q : Fin (3 ^ k) := ⟨x.val / 3, by
      have hx : x.val < 3 ^ (k + 1) := x.isLt
      have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
      omega⟩
    let r : F3 := F3.ofNatMod3 (x.val % 3)
    fun i =>
      if h : i.val < k then
        decodeF3Vec q ⟨i.val, h⟩
      else
        r

theorem ofNatMod3_toNat (a : F3) : F3.ofNatMod3 a.toNat = a := by
  cases a <;> rfl

theorem decode_encodeF3Vec {n : Nat} (v : Fin n → F3) :
    decodeF3Vec (encodeF3Vec v) = v := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    funext i
    have hd : (v (Fin.last k)).toNat < 3 := F3.toNat_lt_three _
    have hdiv : ((encodeF3Vec (fun j : Fin k => v j.castSucc)).val * 3 + (v (Fin.last k)).toNat) / 3 =
        (encodeF3Vec (fun j : Fin k => v j.castSucc)).val := by omega
    have hmod : ((encodeF3Vec (fun j : Fin k => v j.castSucc)).val * 3 + (v (Fin.last k)).toNat) % 3 =
        (v (Fin.last k)).toNat := by omega
    by_cases hlt : i.val < k
    · simp only [encodeF3Vec, decodeF3Vec, hlt, dite_true]
      have hq : (⟨((encodeF3Vec (fun j : Fin k => v j.castSucc)).val * 3 + (v (Fin.last k)).toNat) / 3,
          by
            have hr := (encodeF3Vec (fun j : Fin k => v j.castSucc)).isLt
            have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
            omega⟩ : Fin (3 ^ k)) = encodeF3Vec (fun j : Fin k => v j.castSucc) :=
        Fin.ext hdiv
      rw [hq, ih]
      exact congrArg v (Fin.ext rfl)
    · simp only [encodeF3Vec, decodeF3Vec, hlt, dite_false]
      rw [hmod, ofNatMod3_toNat]
      have heq : Fin.last k = i := by
        apply Fin.ext
        have := i.isLt
        simp [Fin.last]
        omega
      rw [heq]

theorem encodeF3Vec_injective {n : Nat} {u v : Fin n → F3}
    (h : encodeF3Vec u = encodeF3Vec v) : u = v := by
  have h1 := congrArg decodeF3Vec h
  rw [decode_encodeF3Vec, decode_encodeF3Vec] at h1
  exact h1

theorem pow3_strict_mono {a b : Nat} (h : a < b) : 3 ^ a < 3 ^ b := by
  induction h with
  | refl =>
    have hpos : 0 < 3 ^ a := Nat.pow_pos (by decide : 0 < 3)
    have hpow : 3 ^ (a + 1) = 3 ^ a * 3 := Nat.pow_succ 3 a
    omega
  | @step m _ ih =>
    have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide : 0 < 3)
    have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := Nat.pow_succ 3 m
    omega

/-- Round-trip identity for encoding a natural number modulo 3 into `F3` and back to `Nat`. -/
theorem toNat_ofNatMod3 (n : Nat) : (F3.ofNatMod3 (n % 3)).toNat = n % 3 := by
  have h : n % 3 < 3 := Nat.mod_lt n (by decide)
  match hm : n % 3 with
  | 0 => simp [F3.ofNatMod3, F3.toNat]
  | 1 => simp [F3.ofNatMod3, F3.toNat]
  | 2 => simp [F3.ofNatMod3, F3.toNat]
  | _ + 3 => omega

theorem encode_decodeF3Vec {n : Nat} (x : Fin (3 ^ n)) :
    encodeF3Vec (decodeF3Vec x) = x := by
  induction n with
  | zero =>
    apply Fin.ext
    have := x.isLt
    change 0 = x.val
    omega
  | succ k ih =>
    apply Fin.ext
    simp only [encodeF3Vec, decodeF3Vec]
    have hrest : (fun i : Fin k =>
        if h : i.castSucc.val < k then
          decodeF3Vec (⟨x.val / 3, by
            have hx := x.isLt
            have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
            omega⟩ : Fin (3 ^ k)) ⟨i.castSucc.val, h⟩
        else
          F3.ofNatMod3 (x.val % 3)) =
        decodeF3Vec (⟨x.val / 3, by
          have hx := x.isLt
          have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
          omega⟩ : Fin (3 ^ k)) := by
      funext i
      simp only [Fin.val_castSucc, i.isLt, dite_true]
    have hlast : ¬ (Fin.last k).val < k := by simp [Fin.last]
    simp only [hrest, hlast, dite_false]
    rw [ih]
    have hmod := toNat_ofNatMod3 x.val
    change (x.val / 3) * 3 + (F3.ofNatMod3 (x.val % 3)).toNat = x.val
    rw [hmod]
    omega

/-- Finite pigeonhole principle on `F_3` vector spaces: any map `F_3^k → F_3^B` with `B < k`
has a nontrivial collision `c₁ ≠ c₂` with `f c₁ = f c₂`. -/
theorem f3_pigeonhole {k B : Nat} (hBk : B < k) (f : (Fin k → F3) → (Fin B → F3)) :
    ∃ c₁ c₂ : Fin k → F3, c₁ ≠ c₂ ∧ f c₁ = f c₂ := by
  let g : Fin (3 ^ k) → Fin (3 ^ B) := fun x => encodeF3Vec (f (decodeF3Vec x))
  rcases fin_pigeonhole (pow3_strict_mono hBk) g with ⟨x, y, hxy, hgxy⟩
  refine ⟨decodeF3Vec x, decodeF3Vec y, ?_, encodeF3Vec_injective hgxy⟩
  intro hEq
  apply hxy
  have h1 := congrArg encodeF3Vec hEq
  rw [encode_decodeF3Vec, encode_decodeF3Vec] at h1
  exact h1

/-! ### Balanced Binary Tree for `O(log N)` Pure-Kernel Indexing -/

/-- Balanced binary tree for `O(log N)` pure-kernel random access. -/
inductive BTree (α : Type) where
  | leaf (val : α)
  | node (left right : BTree α)
  deriving Repr, BEq

namespace BTree

/-- Lookup element at `idx` using `depth` binary decisions (LSB first). -/
def get {α : Type} (default : α) : Nat → BTree α → Nat → α
  | _, leaf a, _ => a
  | 0, node l _, _ => get default 0 l 0
  | d + 1, node l r, idx =>
    match idx % 2 with
    | 0 => get default d l (idx / 2)
    | _ => get default d r (idx / 2)

end BTree


/-- Four corner values stored per tetrahedron for fast `O(log T)` pure-kernel lookup. -/
structure Quad (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  deriving Repr

def Quad.pick {α : Type} (q : Quad α) : Nat → α
  | 0 => q.c0
  | 1 => q.c1
  | 2 => q.c2
  | _ => q.c3

end Non2LC3SphereCert
