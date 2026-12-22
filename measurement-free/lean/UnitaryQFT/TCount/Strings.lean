import UnitaryQFT.TCount.Pauli

/-! The one-qubit basis and its tensor powers in binary order. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

abbrev Axis := Bool × Bool
abbrev idA : Axis := (false,false)
abbrev xA : Axis := (true,false)
abbrev yA : Axis := (true,true)
abbrev zA : Axis := (false,true)

def sigma (j : Axis) : Sq Bool := Matrix.of fun a b =>
  if a = (j.1 ^^ b) then (if j.1 && j.2 then Complex.I else 1) *
    (if j.2 && b then -1 else 1) else 0

def bitFrame : Frame Bool Axis where
  op := sigma
  ident := idA
  one := by ext a b; cases a <;> cases b <;> simp [sigma]
  herm := by
    rintro ⟨i,j⟩
    ext a b
    cases i <;> cases j <;> cases a <;> cases b <;> simp [sigma]
  iso := by
    rintro ⟨i,j⟩
    ext a b
    cases i <;> cases j <;> cases a <;> cases b <;>
      simp [sigma,Matrix.mul_apply,Complex.I_mul_I]
  dual := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [sigma,Fintype.sum_prod_type,Fintype.sum_bool,Complex.I_mul_I]

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def strings {I : Type} [Fintype I] [DecidableEq I] (e : A ≃ (I → Bool)) : Frame A (I → Axis) where
  op j := Matrix.of fun a b => ∏ i, sigma (j i) (e a i) (e b i)
  ident := fun _ => idA
  one := by
    ext a b
    have h : ∀ i j, sigma idA i j = if i = j then 1 else 0 := by
      intro i j; cases i <;> cases j <;> simp [sigma]
    have iff : (∀ i, e a i = e b i) ↔ a=b := by rw [← funext_iff,e.injective.eq_iff]
    simp [h,Fintype.prod_ite_zero,iff,one_apply]
  herm := by
    intro j
    ext a b
    rw [conjTranspose_apply,of_apply,of_apply,Complex.star_def,map_prod]
    apply prod_congr rfl
    intro i _
    exact congrArg (fun M : Sq Bool => M (e a i) (e b i)) (bitFrame.herm (j i))
  iso := by
    intro j
    ext a b
    have h (u : Axis) (c d : Bool) :
        ∑ y, conj (sigma u y c) * sigma u y d = if c = d then 1 else 0 :=
      congrArg (fun M : Sq Bool => M c d) (bitFrame.iso u) |>.trans Matrix.one_apply
    have iff : (∀ i, e a i = e b i) ↔ a=b := by rw [← funext_iff,e.injective.eq_iff]
    simp only [Matrix.mul_apply,conjTranspose_apply,of_apply,Complex.star_def,map_prod,← prod_mul_distrib]
    rw [Equiv.sum_comp e (fun x => ∏ i, conj (sigma (j i) (x i) (e a i)) * sigma (j i) (x i) (e b i)),
      ← Fintype.prod_sum (fun i y => conj (sigma (j i) y (e a i)) * sigma (j i) y (e b i))]
    simp only [h,Fintype.prod_ite_zero,iff,one_apply,prod_const_one]
  dual := by
    intro a b c d
    have h (x y z w : Bool) :
        (∑ j, sigma j x y * sigma j z w) = if x=w ∧ y=z then 2 else 0 := by
      simpa only [Fintype.card_bool,Nat.cast_ofNat] using bitFrame.dual x y z w
    have iff : (∀ i, e a i = e d i ∧ e b i = e c i) ↔ a=d ∧ b=c := by
      rw [forall_and,← funext_iff,← funext_iff, e.injective.eq_iff,e.injective.eq_iff]
    have hc : Fintype.card A = 2^Fintype.card I := by
      rw [Fintype.card_congr e]; simp
    simp only [of_apply,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => sigma j (e a i) (e b i) * sigma j (e c i) (e d i))]
    simp [h,Fintype.prod_ite_zero,iff,hc]

abbrev words (n : ℕ) := strings (I:=Fin n) (bitsEquiv n)

@[simp] theorem word_apply (j : Fin n → Axis) (x y : Word n) :
    (words n).op j x y = ∏ i, sigma (j i) (bit x i) (bit y i) := rfl
