import UnitaryQFT.Quotients.Factors

/-! If the repetitions do not fit, we can discard the whole term. Each repetition costs at least 3p powers of two, so this loses at most one unit in the last retained place. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Replicate

theorem head_bound (x : Ledger m k p) : ‖heads x‖ ≤ 1 := by
  rw [heads,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
  cases hi : x.1 i <;> simp only [Bool.false_eq_true,ite_true,ite_false,norm_one,lead]
  · exact le_rfl
  · exact portion_le _

theorem terms_bound (x : Ledger m (p+5) p) : ‖terms x‖ ≤ 1/2^(3*p*total x) := by
  rw [terms_eq,norm_mul,norm_prod]
  apply (mul_le_of_le_one_left (by positivity) (head_bound x)).trans
  calc
    _ ≤ ∏ i, (1/(2:ℝ)^(3*p)) ^ amount x i := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow,ratioB,norm_div,norm_pow,Complex.norm_ofNat]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (portion_le _) (by positivity)) _
    _ = _ := by rw [prod_pow_eq_pow_sum,div_pow,one_pow,←pow_mul];rfl

theorem reserve (hp : 3 ≤ p) (hJ : 0 < J) (h : J*slots (p+5) < n) :
    limit p ≤ 3*p*n := by
  have hb := (Sampling.budget (p:=p+5) (by omega)).lower
  exact hb.trans (Nat.mul_le_mul (by omega)
    ((Nat.le_mul_of_pos_left _ hJ).trans h.le))

def fits (J : ℕ) (x : Ledger m (p+5) p) := decide (total x ≤ J*slots (p+5))

theorem discarded (hp : 3 ≤ p) (hJ : 0 < J) {x : Ledger m (p+5) p} (h : fits J x ≠ true) :
    ‖0 - terms x‖ ≤ 1 / 2^limit p := by
  rw [zero_sub,norm_neg]
  simp only [fits,ne_eq,decide_eq_true_eq,not_le] at h
  exact (terms_bound x).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (reserve hp hJ h)))

set_option maxHeartbeats 800000 in
def amountCode (p : ℕ) (i : Fin m) :
    Code (fun z : Ledger m (p+5) p => (↑(amount z i) : Slot.Count (p+5))) (100000*(p+5)) := by
  let z := Wires.root (Ledger m (p+5) p)
  refine ((Slot.chooseWord (z.fst.idx i).flag (z.snd.idx i).fst.word (Slot.width (p+5)) 0).same
    ?_).weaken (by unfold Slot.width;omega)
  intro x
  simp [amount,z,Wires.root,Wires.fst,Wires.snd,Wires.idx]

def totalCode (m p : ℕ) :
    Code (fun z : Ledger m (p+5) p => (↑(total z) : Slot.Count (p+5))) (1000000*(m+1)*(p+5)) :=
  ((Slot.tally (f:=fun i (z : Ledger m (p+5) p) => (↑(amount z i):Slot.Count (p+5)))
    (amountCode p)).same (fun z => Slot.tally_eq (amount z))).weaken (by
      unfold Slot.cost Slot.width; ring_nf;omega)

def fitsCode (hm : m ≤ 2^(p+5)) (J : ℕ) : Code (fits (m:=m) (p:=p) J) (2000000*(m+1)*(p+5)) := by
  refine (((totalCode m p).thenDo (wordOrder _) (leConst _ (J*slots (p+5)))).same ?_).weaken
    (by unfold Slot.width;ring_nf;omega)
  intro z
  have h : total z < 2^Slot.width (p+5) := Slot.fits hm _ fun i => by
    have := ZMod.val_lt (z.2 i).1
    unfold amount;split <;> omega
  rw [ZMod.val_natCast_of_lt h]
  rfl

end Quotients

end UnitaryQFT.Preprocessing.Wired
