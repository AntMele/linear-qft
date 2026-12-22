import HexagonV2.Factorial.Uniform
import HexagonV2.Factorial.Cut

/-!
# Exact average over a bank of physical rows

For a fixed address assignment the active samples consist of one key
per factor and one threshold and draw per extra comparison. There are
three bits of exponent per width bit left to charge after making each
threshold a uniform word.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open HexagonV2.Transport
variable {H : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def splitDraws (n p H : ℕ) :
    (Fin n → Draws p H) ≃
      (Fin n × Fin H → Word (5*p)) × (Fin n × Fin H → Word p × Word p) where
  toFun z := (keyAt z, fun q => (thresholdAt z q, drawAt z q))
  invFun x t := (fun a => x.1 (t,a), fun a => (x.2 (t,a)).1, fun a => (x.2 (t,a)).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem factor (hc : Requested d addr) (K : Coverage H j addr) (F : Coverage H J addr)
    (z : Fin n → Draws p H) :
    (if works j J addr z then (1:ℂ) else 0) =
      (∏ i, keyTest (fun a => keyAt z (K.read i a))) *
      ∏ i, fillerTest (j i).val
        (fun a => (thresholdAt z (F.read i a), drawAt z (F.read i a))) := by
  simp only [keyTest, fillerTest, Fintype.prod_ite_zero, prod_const_one]
  rw [if_congr (works_iff hc K F z) rfl rfl]
  split_ifs <;> norm_num <;> tauto

/-- Acceptance probability of the physical checks before charging the remaining exponent. -/
theorem avg_ok (j J : Counts g p) (hH : 0 < H) (hc : Requested d addr)
    (hfit : ∀ i, max (j i).val (J i).val ≤ (d i).val * H) :
    avg (fun z : Fin n → Draws p H => if works j J addr z then (1:ℂ) else 0) =
      (∏ i, keys p (j i).val) * (∏ i, series p (j i).val (J i).val) *
      2^(3*p*(∑ i, (J i).val)) := by
  obtain ⟨K⟩ := coverage (u:=j) hc hH (fun i => (le_max_left _ _).trans (hfit i))
  obtain ⟨F⟩ := coverage (u:=J) hc hH (fun i => (le_max_right _ _).trans (hfit i))
  let f := fun x : Fin n × Fin H → Word (5*p) =>
    ∏ i, keyTest (fun a => x (K.read i a))
  let r := fun y : Fin n × Fin H → Word p × Word p =>
    ∏ i, fillerTest (j i).val (fun a => y (F.read i a))
  refine (avg_equiv (splitDraws n p H)
    (fun z => if works j J addr z then 1 else 0) (fun v => f v.1 * r v.2)
    (factor hc K F)).trans ?_
  have hk : avg f = ∏ i, keys p (j i).val := avg_groups K (fun _ => keyTest)
  have he : avg r = ∏ i, avg (fillerTest (p:=p) (k:=(J i).val) (j i).val) :=
    avg_groups F (fun i => fillerTest (j i).val)
  rw [avg_product, hk, he]
  simp only [avg_fillerTest, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, mul_assoc]

end HexagonV2.Factorial
