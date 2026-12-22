import HexagonV2.Ports.Ledger

/-!
# Counting remote addresses

A remote query must pay for its distance in the exponent.
This limits the total number of remote addresses without
making any assumption about the input or output bits.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}


open HexagonV2.Lookup

theorem far_cost {S : Side} {a : Label p} {i : ℕ}
    (hp : 16 ≤ p) (hqt : t+128*p ≤ q) (hD : p+1 ≤ 2^D)
    (h : legal q t g D i a.1) (hf : far S D i a = true) :
    2^D ≤ 2 * exponent q a := by
  cases S with
  | high => simp [far] at hf
  | digit =>
    simp only [far,decide_eq_true_eq] at hf
    unfold exponent
    omega
  | low =>
    simp only [far,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hf
    have hr : right a.1 ≤ q := by
      have hh := h.2.2.2
      split_ifs at hh <;> omega
    have hd : 0 < 2^D := by positivity
    have hb : (left a.1 / 2^D + 2) * 2^D ≤ q * word a.1 :=
      (Nat.le_div_iff_mul_le hd).mp (h.2.1.symm ▸ hf.2)
    rw [add_mul] at hb
    have hu := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (left a.1 / 2^D))
    rw [Nat.succ_mul] at hu
    simp only [exponent,cost,hf.1,Bool.false_eq_true,if_false]
    omega

abbrev questions (S : Side) (q D u : ℕ) (z : Records n (2^h) p) :=
  ask S q D u z.1 z.2

theorem local_count (S : Side) (z : Records n (2^h) p) :
    locals (questions S q D u z) ≤ occupancy z := by
  simp only [locals,population,nearby,questions,ask,request,occupancy,fields]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · rename_i h
    simp [ (Bool.and_eq_true _ _).mp h |>.1 ]
  · exact Nat.zero_le _

theorem far_count (S : Side) {z : Records n (2^h) p} (hp : 16 ≤ p)
    (hqt : t+128*p ≤ q) (hD : p+1 ≤ 2^D) (hz : regular q t g D z) :
    globals (questions S q D u z) * 2^D ≤ 2 * weight q z := by
  unfold globals population weight
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum,distant,Equiv.symm_apply_apply,questions,ask,request,fields]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hu : useAt (z.1 i) j = true
  · have hh := hz i j hu
    simp only [hu, if_true,Bool.true_and]
    split
    · rename_i hf
      rw [one_mul]
      exact far_cost hp hqt hD hh hf
    · simp
  · simp [hu]

end HexagonV2.Ports
