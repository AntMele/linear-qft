import UnitaryQFT.Gather.Collect
import UnitaryQFT.Sampling.Average

/-! Each requested rank has its own output slot. Sampling one register per slot is therefore equivalent to sampling independently at every requested rank. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


open Sampling

abbrev Ranks (x : Data m p A) := Σ i, Fin (amount x i)
abbrev Family (x : Data m p A) (D : Type) := ∀ i, Fin (amount x i) → D

variable {tag : Fin m → ℕ → Fin n}

def index (h : Maps x y tag) (i : Ranks x) : Active y.1 :=
  ⟨tag i.1 i.2.val, h.live i.1 i.2.val i.2.isLt⟩

theorem bijection (h : Maps x y tag) (hc : Copies x y) :
    Function.Bijective (index h) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain ⟨hi,hj⟩ := h.distinct _ _ _ _ j.isLt j'.isLt (congrArg Subtype.val he)
    subst i'
    rw [Fin.ext hj]
  · simp only [Ranks,Fintype.card_sigma,Fintype.card_fin,Active,Fintype.card_subtype]
    exact (Copies.card hc).symm

def pull (x : Data m p A) (tag : Fin m → ℕ → Fin n)
    (t : Fin n → D) : Family x D := fun i j => t (tag i j.val)

def curry (x : Data m p A) (D : Type) : (Ranks x → D) ≃ Family x D where
  toFun f i j := f ⟨i,j⟩
  invFun f i := f i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem independent [Fintype D] [Nonempty D] (h : Maps x y tag) (hc : Copies x y)
    (f : Family x D → ℂ) : avg (fun t => f (pull x tag t)) = avg f := by
  classical
  let e := Equiv.ofBijective _ (bijection h hc)
  let a := (Equiv.arrowCongr e.symm (Equiv.refl D)).trans (curry x D)
  let split := Equiv.piEquivPiSubtypeProd (fun i => y.1 i = true) (fun _ => D)
  rw [avg_equiv split (fun t => f (pull x tag t)) (fun t => f (a t.1)) (fun _ => rfl),avg_pairs]
  simp only [avg_constant]
  exact avg_equiv a _ _ (fun _ => rfl)

theorem weight_pull [AddCommMonoid T] (h : Maps x y tag) (hc : Copies x y)
    (t : Fin n → D) (f : Word p × A → D → T) :
    (∑ j, if y.1 j then f (y.2 j) (t j) else 0) =
      ∑ i, ∑ j : Fin (amount x i), f (((j.val:ℕ):Word p),(x.2 i).2) (pull x tag t i j) := by
  have he : (∑ j, if y.1 j then f (y.2 j) (t j) else 0) =
      ∑ i : Active y.1, f (y.2 i.val) (t i.val) := by
    rw [←sum_filter]
    exact sum_subtype _ (fun i => by simp) _
  rw [he,←(Equiv.ofBijective _ (bijection h hc)).sum_comp
    (fun i : Active y.1 => f (y.2 i.val) (t i.val)), Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact congrArg (fun z => f z (t (tag i j.val))) (h.read i j j.isLt)

end Gather

end UnitaryQFT.Preprocessing.Wired
