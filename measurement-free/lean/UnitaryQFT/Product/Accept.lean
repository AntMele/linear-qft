import UnitaryQFT.Product.AcceptCore

/-! The accepted transcript circuit from Appendix G. Its error bound is
for the entire transcript vector, with no factor for the number of masks. -/
noncomputable section
namespace UnitaryQFT.Product.Accept
open LinearQFT LinearQFT.Circuit Finset Seed Matrix Mask
open Encoding hiding Bits
open scoped Classical
variable {D R : Type} [Reg D] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] {k m C g h : ℕ} {ε : ℝ}
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

def residue (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (x : G) (r : P) :=
  ∏ j, ∏ i, if maskEquiv (translate F) (x,r) j i
    then LinearQFT.phase (-(2*a j i)) else 1

omit [DecidableEq R] in
theorem residue_norm (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (x : G) (r : P) : ‖residue F a x r‖ = 1 := by
  simp only [residue,norm_prod]
  refine prod_eq_one (fun j _ => prod_eq_one (fun i _ => ?_))
  split <;> simp

theorem signs_twist (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (x : G) (s r : P) :
    signs F 0 x s r * residue F a x r * sc (Fintype.card R)^m =
    F.twist a (maskEquiv (translate F)) x r s / Fintype.card P := by
  have hc : sc (Fintype.card R)^m * sc (Fintype.card R)^m = (Fintype.card P:ℂ)⁻¹ := by
    rw [← mul_pow,sc_mul,inv_pow]
    simp [Planes]
  have hb : band (m:=m) 0 = univ := by ext; simp [band]
  rw [div_eq_mul_inv,← hc]
  simp only [signs,hb,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    residue,Family.twist,amplitude,signAmplitude,signTerm,Family.guess,character,charBit]
  ring

theorem formula (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (x : G) (L : ℝ) (b : P → ℂ) (w : ℂ) :
    raw F L x (fun r => w * (residue F a x r * b r)) =
      fun s => w * Transfer.perturbed F a L b s x := by
  funext s
  unfold raw Transfer.perturbed
  split
  · rw [sum_div,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have h := signs_twist F a x s r
    rw [mul_div_assoc (b r),← h]
    ring
  · simp

theorem compile (F : Seed.Family k C R) {x : D → G}
    (hx : Projection x) (hr : Fintype.card R ≤ 4*k) (hc : Computes F.candidate (g*k))
    (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L)
    (a : D → Fin m → (Fin k ⊕ R) → ℝ) (b : D → P → ℂ)
    (w : D → ℂ) (hw : ∀ z, ‖w z‖ = 1)
    {f : D × (R → Word m) → ℂ} (hu : Compiles (diagonal f) h)
    (he : ∀ z r, ‖f (z,r) - w z * ((∏ j, ∏ i,
      if Mask.maskEquiv (Mask.translate F) (x z, Mask.planes r) j i
      then LinearQFT.phase (-(2*a z j i)) else 1) * b z (Mask.planes r))‖ ≤ ε) :
    ∃ (U : Sq (D × P)) (r : D → P → ℂ),
      Compiles U (h+(5*g+2000*C+150000)*k*m) ∧
      (∀ z s, U (z,s) (z,zeros P) = w z * r z s) ∧
      ∀ z, ∑ s, ‖r z s - Transfer.perturbed F (a z) L (b z) s (x z)‖^2 ≤ ε^2 := by
  obtain ⟨U,hU,hc'⟩ := raw_cost F hx hr hc hm L hl hu
  let e (z : D) (r : P) := f (z,decodePlanes r) / (w z * residue F (a z) (x z) r)
  have heq (z : D) (r : P) :
      f (z,decodePlanes r) = w z * (residue F (a z) (x z) r * e z r) := by
    have hh : w z * residue F (a z) (x z) r ≠ 0 := by
      rw [← norm_ne_zero_iff,norm_mul,hw,residue_norm,one_mul]
      exact one_ne_zero
    rw [← mul_assoc,show e z r = _ from rfl,mul_div_cancel₀ _ hh]
  refine ⟨U,fun z s => Transfer.perturbed F (a z) L (e z) s (x z),hU,?_,?_⟩
  · intro z s
    rw [hc',show (fun r => f (z,decodePlanes r)) = _ from funext (heq z),formula]
  intro z
  have hb (r : P) : ‖e z r-b z r‖ ≤ ε := by
    have hh := he z (decodePlanes r)
    rw [planes_decode,heq] at hh
    change ‖w z * _ - w z * (residue F (a z) (x z) r * b z r)‖ ≤ ε at hh
    rwa [← mul_sub,← mul_sub,norm_mul,norm_mul,hw,residue_norm,one_mul,one_mul] at hh
  refine le_trans (sum_le_sum ?_) (Transfer.weighted _
    (F.triangular (a z) _ (Mask.carry F) (Mask.carry_low F) (Mask.mask_linear F) (x z))
    (fun _ _ => amplitude_norm ..) (fun r => e z r-b z r) hb)
  intro s _
  simp only [Transfer.perturbed]
  split
  · rw [← sub_div,← sum_sub_distrib]
    simp only [sub_mul]
    exact le_rfl
  · simp [sq_nonneg]

end UnitaryQFT.Product.Accept
