import UnitaryQFT.Product.TicketCompareReciprocal
import UnitaryQFT.Product.LabelArithmetic

/-! A selected digit of a reciprocal. The denominator and each
multiplier are circuit constants. We never form a large power of two
on a quantum register, only its remainder modulo the denominator. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Reciprocals
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort
variable {n d j b : ℕ}

def add (j b : ℕ) (u : Word n) : Word n :=
  u + if j-b ≤ u.val then (b:Word n)-j else b

theorem add_value (hb : b < j) (u : Word n) (hu : u.val < j) :
    add j b u = ↑((u.val+b)%j) := by
  by_cases h : j-b ≤ u.val
  · have hl : j ≤ u.val+b := by omega
    rw [add,if_pos h,Nat.mod_eq_sub_mod hl,
      Nat.mod_eq_of_lt (by omega : u.val+b-j < j),Nat.cast_sub hl,Nat.cast_add,
      ZMod.natCast_zmod_val]
    ring
  · rw [add,if_neg h,Nat.mod_eq_of_lt (by omega : u.val+b < j),
      Nat.cast_add,ZMod.natCast_zmod_val]

theorem add_cost (n j b : ℕ) : Computes (add (n:=n) j b) (700*(n+1)) := by
  have ht := Computes.threshold n (j-b)
  have hc := controlled_value ht (Computes.proj (Projection.const ((b:Word n)-j))) (b:Word n)
  have h := (Computes.proj (Projection.self (Word n))).plusWords hc
  convert h.mono (by rw [width_word,addBudget]; omega : _ ≤ 700*(n+1)) using 1
  funext u
  simp [add]

theorem conditional {f : Word n → Word n} (hf : Computes f b) :
    Computes (fun z : Bool × Word n => if z.1 then f z.2 else z.2) (b+180*n) := by
  let X := Bool × Word n
  have hh := (Computes.proj (Projection.self X)).pair (hf.pre Projection.snd)
  have hp : Projection (fun t : X × Word n => t.1.1) :=
    Projection.fst.comp Projection.fst
  have hu := hh.seq (choose_cost hp Projection.snd (Projection.snd.comp Projection.fst))
  exact hu.mono (by rw [width_word];omega)

/-- Iterate a binary product over the low bits of a word. We retain
the input to expose the next bit without recomputing the accumulator. -/
theorem scan {f : Word d → ℕ → Word n} (start : Word n)
    (hi : ∀ x, f x 0 = start) (step : ℕ → Word n → Word n)
    (hc : ∀ i, Computes (step i) b)
    (he : ∀ (x : Word d) (i : ℕ), i < d →
      f x (i+1) = if bit x i then step i (f x i) else f x i) :
    Computes (fun x => f x d) (d*(b+180*n)) := by
  suffices ∀ r ≤ d, Computes (fun x => f x r) (r*(b+180*n)) from this d le_rfl
  intro r hr
  induction r with
  | zero =>
    rw [zero_mul,show (fun x => f x 0) = _ from funext hi]
    exact .proj (Projection.const _)
  | succ r ih =>
    have hp : Projection (fun x : Word d => bit x r) :=
      fun _ => .inr ⟨(⟨r,hr⟩ : Fin d),fun _ => rfl⟩
    rw [show (fun x => f x (r+1)) = _ from funext (fun x => he x r hr),Nat.succ_mul]
    exact (((Computes.proj hp).pair (ih (by omega))).seq (conditional (hc r))).mono (by omega)

def partialMul (n j a : ℕ) (u : Word n) (r : ℕ) : Word n :=
  ↑((a*(u.val%2^r))%j)

theorem partial_step (hj : 0 < j) (hn : j ≤ 2^n) (a : ℕ) (u : Word n) (r : ℕ) :
    partialMul n j a u (r+1) =
      if bit u r then add j ((a*2^r)%j) (partialMul n j a u r) else partialMul n j a u r := by
  have hv : (partialMul n j a u r).val = (a*(u.val%2^r))%j := by
    rw [partialMul,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_lt _ hj).trans_le hn)]
  rw [partialMul,mod_digit,digit_if,bit]
  cases h : u.val.testBit r
  · simp [partialMul]
  · have hu : (partialMul n j a u r).val < j := hv ▸ Nat.mod_lt _ hj
    rw [if_pos rfl,if_pos rfl,add_value (Nat.mod_lt _ hj) _ hu,hv,mul_one,
      Nat.mul_add,← Nat.add_mod]

theorem mul_cost (hj : 0 < j) (hn : j ≤ 2^n) (a : ℕ) :
    Computes (fun x : Word n => (↑((a*x.val)%j) : Word n)) (900*n*(n+1)) := by
  have h := scan (f:=partialMul n j a) 0 (fun x => by simp [partialMul,Nat.mod_one])
    (fun r => add j ((a*2^r)%j)) (fun r => add_cost n j _)
    (fun x r _ => partial_step hj hn a x r)
  convert h.mono (by ring_nf;omega : _ ≤ 900*n*(n+1)) using 1
  funext x
  rw [partialMul,Nat.mod_eq_of_lt (ZMod.val_lt x)]

def power (n j : ℕ) (u : Word d) (r : ℕ) : Word n := ↑(2^(u.val%2^r)%j)

theorem power_value (hj : 0 < j) (hn : j ≤ 2^n) (u : Word d) (r : ℕ) :
    (power n j u r).val = 2^(u.val%2^r)%j := by
  rw [power,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_lt _ hj).trans_le hn)]

theorem power_cost (d : ℕ) (hj : 0 < j) (hn : j ≤ 2^n) :
    Computes (fun x : Word d => (↑(2^x.val%j) : Word n)) (1000*d*(n+1)^2) := by
  have h := scan (f:=power (d:=d) n j) (↑(1%j))
    (fun x => by simp [power,Nat.mod_one])
    (fun r (v : Word n) => (↑((2^(2^r)*v.val)%j : ℕ) : Word n))
    (fun r => mul_cost hj hn _)
    (by
      intro x r _
      rw [power,mod_digit,digit_if,bit]
      cases he : x.val.testBit r
      · simp [power]
      · simp only [if_true,power_value hj hn,mul_one,pow_add,Nat.mul_mod_mod]
        rw [mul_comm])
  convert h.mono (by ring_nf;omega : _ ≤ 1000*d*(n+1)^2) using 1
  funext x
  rw [power,Nat.mod_eq_of_lt (ZMod.val_lt x)]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Reciprocals
