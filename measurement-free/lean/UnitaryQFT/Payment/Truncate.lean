import UnitaryQFT.Payment.Coin

/-! Before the cutoff, the probability of acceptance is the desired weight. Above it the test returns zero, and each discarded weight is exponentially small. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

noncomputable def target (z : Data c p) (a : Angles p) : ℂ :=
  7*2^refund z.2.1 / 2^charges z * Circle.contribution (digitRequest z.2.1 a)

theorem target_eq (z : Data c p) (a : Angles p) (hk : credit z.2.1 ≤ total z a) :
    target z a =
    if ∀ i, i.val < (digitRequest z.2.1 a).1.val → Circle.digit (a i) = true
    then (7:ℂ)/2^(total z a-refund z.2.1) else 0 := by
  let r := digitRequest z.2.1 a
  change _ = if ∀ i, i.val < r.1.val → Circle.digit (r.2 i) = true then _ else _
  unfold target Circle.contribution
  dsimp only [r]
  split
  · have hh : refund z.2.1 ≤ total z a := by unfold credit at hk;omega
    have he : (2:ℂ)^charges z * 2^Circle.mass (digitRequest z.2.1 a) =
        2^refund z.2.1 * 2^(total z a-refund z.2.1) := by
      rw [←pow_add,←pow_add,Nat.add_sub_of_le hh]
      rfl
    field_simp
    linear_combination -he
  · rw [mul_zero]

theorem discarded (h : Checks.bits p < n) (hc : 4*(k+3) ≤ n) :
    ‖(7:ℂ)/2^(n-k)‖ ≤ (1:ℝ)/2^Quotients.limit p := by
  have hh := Checks.upper h hc
  have hd : Quotients.limit p + 3 ≤ n-k := by omega
  rw [norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_ofNat,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
  rw [pow_add,mul_comm]
  gcongr
  norm_num

theorem accuracy (z : Data c p) (a : Angles p)
    (hk : 4*credit z.2.1 ≤ total z a) (hn : total z a < 2^widthAt p) :
    ‖probability z a - target z a‖ ≤ (1:ℝ)/2^Quotients.limit p := by
  have hc : credit z.2.1 ≤ total z a := by omega
  rw [probability_eq z a hc hn,target_eq z a hc]
  by_cases hu : total z a ≤ Checks.bits p
  · have hd : Circle.mass (digitRequest z.2.1 a) ≤ 2*2^(p+5) :=
      le_trans (Nat.le_add_left _ _) (hu.trans (covered p))
    have hb := Circle.accepts_iff c hd
    simp only [hu,and_true,hb]
    change ‖(if ∀ i, i.val < (digitRequest z.2.1 a).1.val → Circle.digit (a i) = true
      then (7:ℂ)/2^(total z a-refund z.2.1) else 0) - _‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  · simp only [hu,and_false,ite_false,zero_sub,norm_neg]
    split
    · exact discarded (not_le.mp hu) hk
    · rw [norm_zero]; positivity

end Payment

end UnitaryQFT.Preprocessing.Wired
