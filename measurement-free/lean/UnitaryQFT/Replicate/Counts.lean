import UnitaryQFT.Replicate.Transport

/-! A function of the emitted rows sums to the same value as a sum over the requested ranks. This characterization also counts all occupied slots. -/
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


def amount (x : Data m p A) (i : Fin m) :=
  if x.1 i then (x.2 i).1.val else 0

def total (x : Data m p A) := ∑ i, amount x i

def weight [AddCommMonoid T] (v : Rows m A) (f : A → T) :=
  ∑ i, if v.1 i then f (v.2 i) else 0

theorem weight_card (v : Rows m A) :
    weight v (fun _ => 1) = (support v.1).card := by
  simp [weight,support]

theorem weight_active [AddCommMonoid T] (v : Rows m A) (f : A → T) :
    weight v f = ∑ i : Active v.1, f (v.2 i) := by
  rw [weight,←sum_filter]
  exact (Finset.sum_subtype _ (fun i => by simp) _)

theorem weight_compress [Reg A] [AddCommMonoid T] (c : Machine) (l : Codec A a) (n : ℕ)
    (v : Rows m A) (h : (support v.1).card ≤ n) (f : A → T) :
    weight (compress c l n v) f = weight v f := by
  obtain ⟨e,he⟩ := delivered c l (Codec.plain 1) n v h
  rw [weight_active,weight_active]
  exact (Fintype.sum_equiv e _ _ fun i => congrArg f (he i).1.symm).symm

def ordered [AddCommMonoid T] (x : Data m p A) (f : Word p × A → T) :=
  ∑ i, ∑ j ∈ range (amount x i), f ((j:Word p),(x.2 i).2)

def Copies (x : Data m p A) (y : Data n p A) : Prop :=
  ∀ {T : Type} [AddCommMonoid T] (f : Word p × A → T), weight y f = ordered x f

theorem Copies.card (h : Copies x y) : (support y.1).card = total x := by
  rw [←weight_card,h]
  simp [ordered,total]

theorem ordered_weight [AddCommMonoid T] (x : Data m p A) (f : Word p × A → T) :
    ordered x f = weight x (fun y => ∑ j ∈ range y.1.val, f ((j:Word p),y.2)) := by
  refine sum_congr rfl fun i _ => ?_
  cases h : x.1 i <;> simp [amount,h]

theorem ordered_compress [Reg A] [AddCommMonoid T] (c : Machine) (l : Codec A a) (n : ℕ)
    (h : (support x.1).card ≤ n) (f : Word p × A → T) :
    ordered (compress c ((Codec.plain p).prod l) n x) f = ordered x f := by
  rw [ordered_weight,ordered_weight,weight_compress _ _ _ _ h]

theorem ordered_card (x : Data m p A) : ordered x (fun _ => 1) = total x := by
  simp [ordered,total]

end Replicate

end UnitaryQFT.Preprocessing.Wired
