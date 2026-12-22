import HexagonV2.Pay.Test
import HexagonV2.Arithmetic.CompareWord

/-!
# Counting charged bits in logarithmic depth

The output length is a parameter. The circuit uses a growing-width
tree and a final change of width.
-/

noncomputable section
namespace HexagonV2.Pay
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Marks HexagonV2.Arithmetic HexagonV2.Scan
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical
variable {p g n s k w c a b d r u v m : ℕ} {A B : Type} [Reg A] [Reg B]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Checks

omit [Fintype A] [DecidableEq A] in
theorem price_count (x : A) : count (Reg.enc x) = price x := by rw [count,card_filter]; rfl

theorem count_cost : ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] (r : ℕ),
    Computes (fun x : A => (price x : Word r))
      (c*(width A+r+1)) (c*(Nat.clog 2 (width A)+r+1)) := by
  obtain ⟨C,hC⟩ := Arithmetic.plus_cost
  refine ⟨8*C+1000,fun A _ _ _ r => ?_⟩
  let k := Nat.clog 2 (width A)
  have hk : width A ≤ 2^k := Nat.le_pow_clog (by decide) _
  obtain ⟨f,hf,ef⟩ := pad (I:=Pos A) hk
  obtain ⟨t,ht,et⟩ := Arithmetic.tree hC k
  have hc := (((hf.input (bits_layout A)).seq ht).seq
    (read_cost (k+1))).seq (pick_widen r (k+1)).compute
  apply (hc.change ?_).mono
  · have hh : 2^k ≤ 2*(width A+1) := (round_length _).1
    have hu := Nat.mul_le_mul_right (C+40) (show nodes k ≤ 8*(width A+1) by unfold nodes; omega)
    have hv : k ≤ width A := (round_length _).2
    rw [width_word]
    ring_nf at hu ⊢
    omega
  · dsimp [k]; ring_nf; omega
  · intro x
    have hh : total (t (f (Reg.enc x))) < 2^(k+1) := by
      rw [et]
      exact (ones_bound (f _)).trans_lt (by rw [Fintype.card_fin]; gcongr <;> omega)
    simp only [widen,total_read _ hh,et,ef,price_count]

def cond (x : Word s × Word s) := decide (x.2.val ≤ x.1.val)

theorem cond_cost : ∃ c : ℕ, ∀ s, Computes (cond (s:=s)) (c*(s+1)) (c*(s+1)) := by
  obtain ⟨c,hc⟩ := comparison_cost
  refine ⟨c+30,fun s => ?_⟩
  have hh := ((hc s).seq (Pick.fst Bool Bool).compute).seq negate
  apply (hh.change ?_).mono
  · rw [width_bool]; ring_nf; omega
  · have := Nat.mul_le_mul_left c (round_length s).2
    ring_nf; omega
  · intro x
    by_cases h : x.2.val ≤ x.1.val
    · simp [cond,verdict,h,not_lt.mpr h]
    · simp [cond,verdict,h,lt_of_not_ge h]

def collect (z : A × Coins n) :=
  (z.1,full (Word 3),chain z.2.2)

theorem collect_cost : ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] (n : ℕ),
    Computes (collect (A:=A) (n:=n)) (c*(width A+n+1)) (c*(Nat.clog 2 n+1)) := by
  obtain ⟨c,hc⟩ := chain_cost
  refine ⟨c+60,fun A _ _ _ n => ?_⟩
  have hh := ((Computes.copy A).onFirst (Coins n)).fork
    ((Computes.const _ (full (Word 3))).fork (((hc n).onSecond (Word 3)).onSecond A))
  exact hh.mono (by rw [width_word]; ring_nf; omega) (by ring_nf; omega)

omit [Fintype A] [DecidableEq A] in
theorem amount (z : A × Coins n) :
    price (collect z) = price z.1+3+price (chain z.2.2) := by
  rw [collect,price_prod,price_prod,price_full,width_word,add_assoc]

end HexagonV2.Pay
