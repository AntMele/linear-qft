import HexagonV2.Marks.Tree
import UnitaryQFT.Lottery.Distribution

/-!
# Exact probability of fixing a subset of fair bits

A valid description may leave different positions free for different
outcomes. We sum over the outcomes by charging only the specified bits.
-/

noncomputable section
namespace HexagonV2.Marks
open LinearQFT LinearQFT.Circuit Finset

variable {A B C I J : Type} [Reg A] [Reg B] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ}

open HexagonV2.Physical HexagonV2.Scan

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical


theorem probability [Fintype A] (m v : A) :
    avg (fun z : A => if Fits m v z then (1:ℂ) else 0) = 1/2^(price m) := by
  let f (i : Pos A) (b : Bool) : ℂ :=
    if atBit m i = true → b = atBit v i then 1 else 0
  have he (z : A) : (if Fits m v z then (1:ℂ) else 0) =
      ∏ i : Pos A, f i (Reg.enc z i) := by
    simp only [f,Fintype.prod_ite_zero,prod_const_one,Fits,atBit]
    split_ifs <;> rfl
  have h (i : Pos A) : avg (f i) = 1 / 2^(if atBit m i then 1 else 0 : ℕ) := by
    simp only [avg,Fintype.sum_bool,Fintype.card_bool,f]
    cases atBit m i <;> cases atBit v i <;> norm_num
  rw [avg_equiv Reg.enc _ (fun z : Pos A → Bool => ∏ i, f i (z i)) he,
    Lottery.avg_prod (X:=fun _ => Bool) f]
  simp_rw [h]
  rw [prod_div_distrib,prod_const_one,Finset.prod_pow_eq_pow_sum]
  rfl

theorem weighted [Fintype A] (m v : A) (c : ℂ) :
    avg (fun z => if Fits m v z then c else 0) = c/2^(price m) := by
  have hh (z : A) : (if Fits m v z then c else 0) =
      c * (if Fits m v z then 1 else 0) := by split <;> simp
  simp_rw [hh]
  rw [avg_mul,probability,mul_one_div]

omit [Reg B] in
theorem partition [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (ok : A → Bool)
    (active : B → Prop) (mask expected : B → A)
    (h : ∀ y z, (ok z = true ∧ f z=y) ↔ active y ∧ Fits (mask y) (expected y) z)
    (p : A → ℂ) (v : B → ℂ) (hv : ∀ z, ok z=true → p z = v (f z)) :
    avg (fun z => if ok z then p z else 0) =
      ∑ y, if active y then v y / 2^(price (mask y)) else 0 := by
  have he (z : A) : (if ok z then p z else 0) = (if ok z then v (f z) else 0) := by
    split
    · exact hv z ‹_›
    · rfl
  simp_rw [he]
  rw [Lottery.expand]
  apply sum_congr rfl
  intro y _
  unfold Lottery.probability
  simp_rw [h]
  by_cases hy : active y
  · simp only [hy,true_and,if_true]
    rw [probability,mul_comm,mul_one_div]
  · simp [hy,avg]

end HexagonV2.Marks
