import HexagonV2.Pay.Leading
import HexagonV2.Factorial.Uniform

/-!
# Exact payment and its cutoff

The first three bits give probability seven eighths. We compare
the remaining exponent with the number of initial ones, so the
comparison automatically rejects an exponent beyond the register.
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


abbrev Coins (n : ℕ) := Word 3 × Fresh n

def accept (w v : ℕ) (z : Coins n) : Bool :=
  decide (z.1 ≠ 0 ∧ v ≤ w+3+price (chain z.2))

def payment (n w v : ℕ) : ℂ :=
  avg (fun z : Coins n => if accept w v z then 1 else 0)

def ideal (w v : ℕ) : ℂ := 7 * 2^w / 2^v

theorem three : avg (fun x : Word 3 => if x ≠ 0 then (1:ℂ) else 0) = 7/8 := by
  have he (x : Word 3) : (if x ≠ 0 then (1:ℂ) else 0) =
      1-(if x = 0 then 1 else 0) := by split_ifs <;> simp_all
  simp_rw [avg_words,he,sum_sub_distrib]
  norm_num [Word,ZMod.card]

theorem exact_payment (h : w+3 ≤ v) (hv : v ≤ w+3+n) : payment n w v = ideal w v := by
  let d := v-(w+3)
  have he : d ≤ n := by unfold d; omega
  have eq (z : Coins n) : (if accept w v z then (1:ℂ) else 0) =
      (if z.1 ≠ 0 then 1 else 0) *
        (if Fits (first n d) (full (Fresh n)) z.2 then 1 else 0) := by
    simp only [← leading _ he,accept,decide_eq_true_eq]
    have hh : v ≤ w+3+price (chain z.2) ↔ d ≤ price (chain z.2) := by unfold d; omega
    simp only [hh]
    split_ifs <;> norm_num <;> tauto
  unfold payment
  simp_rw [eq]
  rw [Factorial.avg_product (fun x : Word 3 => if x ≠ 0 then (1:ℂ) else 0)
    (fun z => if Fits (first n d) (full (Fresh n)) z then 1 else 0),
    three,Marks.probability,price_first he,ideal,show v=w+3+d by unfold d; omega,
    pow_add,pow_add]
  field_simp
  ring

theorem rejected (h : w+3+n < v) : payment n w v = 0 := by
  have he (z : Coins n) : accept w v z = false := by
    have hu := price_le (chain z.2)
    simp only [Fresh,width_array,width_bool,Fintype.card_fin] at hu
    rw [accept,decide_eq_false_iff_not]; exact fun h => by omega
  simp [payment,he,avg]


theorem small (h : w+3+n ≤ v) : ‖ideal w v‖ ≤ 1/(2:ℝ)^n := by
  simp only [ideal,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ 2^3*(2:ℝ)^w*2^n := by gcongr; norm_num
    _ ≤ _ := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem error (n : ℕ) (h : w+3 ≤ v) : ‖payment n w v - ideal w v‖ ≤ 1/(2:ℝ)^n := by
  rcases le_or_gt v (w+3+n) with hv|hv
  · rw [exact_payment h hv,sub_self,norm_zero]; positivity
  · rw [rejected hv,zero_sub,norm_neg]
    exact small hv.le

end HexagonV2.Pay
