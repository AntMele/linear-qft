import UnitaryQFT.Replicate.Merge

/-! The capacity halves at each call. Only inputs that need at least two copies enter the smaller circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}

variable [Reg A] (c : Machine) (l : Codec A a)


def compact (n : ℕ) (x : Data m p A) :=
  compress c ((Codec.plain p).prod l) n x

def produce (p : ℕ) : (k : ℕ) → {m : ℕ} → Data m p A → Data (c.size (2^k)) p A
  | 0,_,x => compact c l 1 (oddRows x)
  | k+1,_,x =>
    let sub := compact c l (2^k) (downs x)
    compact c l (2^(k+1)) (combine x (produce p k sub))

omit [Reg A] in
theorem enough (h : total x ≤ 2^(k+1)) :
    (support (downs x).1).card ≤ 2^k := by
  rw [pow_succ] at h
  have := down_le x
  exact (count_le x).trans (by omega)

theorem sub_count (h : total x ≤ 2^(k+1)) :
    total (compact c l (2^k) (downs x)) ≤ 2^k := by
  rw [←ordered_card,compact,ordered_compress _ _ _ (enough h),ordered_card]
  have := down_le x
  rw [pow_succ] at h
  omega

omit [Reg A] in
theorem leaf (h : total x ≤ 1) : Copies x (oddRows x) := by
  intro T _ f
  refine sum_congr rfl fun i _ => ?_
  have hi := (single_le_sum (f:=amount x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  cases hx : x.1 i
  · simp [amount,hx,oddRows]
  · simp only [amount,hx,if_true] at hi
    have hu : (x.2 i).1.val = 0 ∨ (x.2 i).1.val = 1 := by omega
    rcases hu with hu|hu <;> simp [amount,hx,oddRows,bit,hu,twice]

theorem compressed (h : Copies x y) (hn : total x ≤ k) :
    Copies x (compact c l k y) := by
  intro T _ f
  rw [compact,weight_compress _ _ _ _ (by rw [Copies.card h]; exact hn),h]

theorem correct (k : ℕ) (x : Data m p A) (h : total x ≤ 2^k) :
    Copies x (produce c l p k x) := by
  induction k generalizing m with
  | zero => exact compressed c l (leaf h) h
  | succ k ih =>
    have hv : Copies (downs x) (produce c l p k (compact c l (2^k) (downs x))) := by
      intro T _ f
      rw [ih _ (sub_count c l h) f,compact,ordered_compress _ _ _ (enough h)]
    intro T _ f
    exact compressed c l (combine_copies hv) h f

end Replicate

end UnitaryQFT.Preprocessing.Wired
