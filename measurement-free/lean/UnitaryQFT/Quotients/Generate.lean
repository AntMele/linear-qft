import UnitaryQFT.Quotients.Error

/-! The complete circuit for the factorial denominators. An exact identity separates the probability of choosing the repetition counts from the coefficient approximation. -/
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


open Multiplicity

def constantCost (c : Compact.Machine) :=
  3000 + 9*Replicate.bound c 1 9 + drawCost c (taps c) + 60*taps c

theorem linear_size (c : Compact.Machine) (hp : 3 ≤ p) :
    9 * ((slots p + slots p*(p+(5*p+1+(2*p+1)))) +
      6*(slots p + slots p*(p+(5*p+1+(2*p+1)))) + Replicate.bound c 1 9 * 2^p) +
      drawCost c (taps c)*2^p + (Tiles.rows c p + Tiles.rows c p*(p+(5*p+1+(2*p+1)))) ≤
      constantCost c * 2^p := by
  have hh := slots_space p
  have hh' := Nat.mul_le_mul_left (slots p) hp
  have hw : Tiles.rows c p * p ≤ taps c * (2*2^p) := (Nat.mul_le_mul_right p (rows_le c p)).trans (by
    rw [mul_assoc];exact Nat.mul_le_mul_left _ hh)
  have hw' := Nat.mul_le_mul_left (Tiles.rows c p) hp
  unfold constantCost
  ring_nf at hh hh' hw hw' ⊢
  omega

def generate (c : Compact.Machine) (hp : 3 ≤ p) (ht : taps c ≤ p) :
    Wide.Net (expression (K:=slots p) (p:=p) c) (1/2^limit p) (constantCost c*2^p) := by
  let f := Replicate.generate (pack p) c (m:=slots p) (p:=p) (J:=1) (D₀:=9)
    (by omega) (by decide) (by simp) (by omega)
  let a := (requestCode (slots p) p).thenDo (pins _ _ _) f
  exact (Tiles.address (drawAll c (enough c hp ht)) (pins _ _ _) a).bound le_rfl (linear_size c hp)

theorem reduce (c : Compact.Machine) (hg : g < 2^p)
    {x : ListOf g p} (h : degree x ≤ slots p) :
    expression c (correct (slots p) x) =
      numerator (correct (slots p) x) / 2^((p+5)*degree x) := by
  rw [expression_eq ((correct_total hg h).trans_le h),correct_total hg h]
  rfl

theorem verified (c : Compact.Machine) (hp : 3 ≤ p) (ht : taps c ≤ p) :
    Size (generate c hp ht).circuit (constantCost c*2^p) ∧
    Inner.Approx (generate c hp ht).circuit (expression (K:=slots p) (p:=p) c) (1/2^limit p) ∧
    ∀ {g}, g < 2^p → ∀ x : ListOf g p, degree x ≤ slots p →
      ‖expression c (correct (slots p) x) * 2^((p+5)*degree x) -
        ∏ i, 1 / (↑(values x i).factorial : ℂ)‖ ≤ (degree x:ℝ) * (1/2^limit p) := by
  refine ⟨(generate c hp ht).cost,(generate c hp ht).works,fun {g} hg x hx => ?_⟩
  rw [reduce c hg hx,div_mul_cancel₀ _ (by simp)]
  exact factorial_error (by omega) hg hx

end Quotients

end UnitaryQFT.Preprocessing.Wired
