import UnitaryQFT.Reciprocal.Approximation

/-! An unused suffix of a register of independent choices contributes a factor one to the average. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def avg (f : A → ℂ) := (∑ x, f x)/(Fintype.card A:ℂ)

theorem avg_pairs [Nonempty B] (f : A × B → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div]
  rw [div_div,mul_comm (Fintype.card A:ℂ)]

theorem avg_constant [Nonempty A] (c : ℂ) : avg (fun _ : A => c) = c := by
  have ha : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ ha]

theorem avg_mul (u : ℂ) (f : A → ℂ) :
    avg (fun i => u*f i) = u*avg f := by rw [avg,avg,←mul_sum,mul_div_assoc]

theorem avg_equiv (e : A ≃ B) (f : A → ℂ) (g : B → ℂ) (h : ∀ a, f a = g (e a)) :
    avg f = avg g := by
  rw [avg,avg,Fintype.card_congr e,←e.sum_comp g]
  exact congrArg (· / (Fintype.card B:ℂ)) (sum_congr rfl fun i _ => h i)

def front (h : k ≤ K) (z : Fin K → A) : Fin k → A :=
  fun i => z (i.castLE h)

theorem average_front [Nonempty A] (h : k ≤ K) (f : (Fin k → A) → ℂ) :
    avg (fun z => f (front h z)) = avg f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  let e := (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) A)
  rw [avg_equiv e (fun z => f (front h z)) (fun z => f z.1) (fun _ => rfl),avg_pairs]
  simp only [avg_constant]

theorem avg_words (f : Word p → ℂ) :
    avg f = (∑ i, f i)/2^p := by simp [avg,Word,ZMod.card]

end Sampling

end UnitaryQFT.Preprocessing.Wired
