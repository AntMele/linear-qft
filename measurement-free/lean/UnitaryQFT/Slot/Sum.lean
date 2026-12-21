import UnitaryQFT.Unary.Length

/-! Add one short word per active slot. The counter holds the largest possible sum even on inputs that will be rejected. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def width (p : ℕ) := 9 + 2*p
abbrev Count (p : ℕ) := Word (width p)
abbrev ListOf (m b : ℕ) := Fin m → Word b

def addAll (m b : ℕ) :
    Code (fun z : ListOf m b => ∑ i, z i) (m*(133*b+1)+7*b) :=
  sumRead (Index.fin m) (r:=fun i j => .inr (i,j)) (v:=fun i (z : ListOf m b) => z i)
    (fun _ _ _ => rfl)

def cost (m n b : ℕ) := m*b + m*(9*n+7*b) + (m*(133*b+1)+7*b)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]

@[inline] def tally {f : Fin m → A → Word b} (c : ∀ i, Code (f i) n) :
    Code (fun z => ∑ i, f i z) (cost m n b) :=
  (gather (Index.fin _) (wordOrder _) c).thenDo (arr (wordOrder b) m) (addAll m b)

theorem fits (hK : K ≤ 2^p) (f : Fin K → ℕ) (hf : ∀ i, f i ≤ 2^p) :
    ∑ i, f i < 2^width p := by
  calc
    _ ≤ ∑ _i : Fin K, 2^p := sum_le_sum fun i _ => hf i
    _ = K*2^p := by simp
    _ ≤ 2^p*2^p := Nat.mul_le_mul_right _ hK
    _ < _ := by
      rw [←pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by unfold width;omega)

theorem tally_eq (f : Fin K → ℕ) :
    ∑ i, (f i:Word b) = (↑(∑ i, f i):Word b) := (Nat.cast_sum _ _).symm

theorem active_sum {k K : ℕ} (h : k ≤ K) (f : Fin K → ℕ) :
    (∑ i, if i.val < k then f i else 0) = ∑ i : Fin k, f (i.castLE h) := by
  rw [←sum_filter]
  refine sum_bij' (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin k))
    (fun i _ => i.castLE h) ?_ ?_ ?_ ?_ ?_
  · intros;exact mem_univ _
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

end Slot

end UnitaryQFT.Preprocessing.Wired
