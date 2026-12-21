import UnitaryQFT.Product.BandCircuit
import UnitaryQFT.Product.SecondAxisBand
import UnitaryQFT.Product.MaskInput
import UnitaryQFT.Product.RepresentAddress

/-! The two calls to the retained phase circuit use the same list of
diagonals. The first call has no displacement. After correlation, it
supplies the compensating factor in the second call. -/
noncomputable section
namespace UnitaryQFT.Product.Band
open LinearQFT LinearQFT.Circuit Finset Matrix Seed Cyclic.Modular SecondAxis
open scoped ComplexConjugate

variable {k C m g d w : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => W m (Fin k)
local notation "A" => W m (Fin k ⊕ R)
local notation "P" => Planes R m

def residue {I : Type} [Fintype I] (w : ℕ) (u : W m I × W m I) :=
  ∏ j : Fin m, ∏ i, if bit (u.1 i) j then phase (-(2*angle w u.2 j i)) else 1

theorem residue_norm {I : Type} [Fintype I] (w : ℕ) (u : W m I × W m I) :
    ‖residue w u‖ ≤ 1 := by
  simp only [residue,norm_prod,apply_ite norm,norm_phase,norm_one,ite_self,prod_const_one]
  exact le_rfl

variable (F : Seed.Family k C R)

def signal (w : ℕ) (x y z : G) (r : P) :=
  ∏ j, ∏ i, if Mask.maskEquiv (Mask.translate F) (x,r) j i then
    phase (-(2*outerAngles F w z y j i)) else 1

omit [DecidableEq R] in
theorem address (w : ℕ) (x y z : G) (r : W m R) :
    residue w (Represent.outer F.check ((x,y,z),r)) = signal F w x y z (Mask.planes r) := by
  unfold residue signal
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  have h : bit ((Represent.outer F.check ((x,y,z),r)).1 i) j =
      Mask.maskEquiv (Mask.translate F) (x,Mask.planes r) j i := by
    change _ = Sum.elim (Mask.planes (x + Mask.translate F (Mask.planes r)) j)
      (Mask.planes r j) i
    rw [Mask.translate_words]
    cases i <;> rfl
  rw [h]; rfl

def initial (w d m c k r : ℕ) := cost w d m (k+r) + 800*(c*k+k+r+1)*(m+1)

theorem first (w d m : ℕ) :
    ∃ f : (W m (Fin k) × W m (Fin k)) × W m R → ℂ,
      Compiles (diagonal f) (initial w d m C k (Fintype.card R)) ∧ ∀ z r,
        ‖f (z,r) - wave z.1 z.2 * (signal F w z.1 z.2 0 (Mask.planes r) * 1)‖ ≤
          1/(2:ℝ)^d := by
  obtain ⟨U,hU,he⟩ := compile w d (Fin k ⊕ R) m
  let f (z : W m (Fin k ⊕ R) × W m (Fin k ⊕ R)) :=
    conj (wave z.1 z.2) * U z z
  have ha (z) : U z z = wave z.1 z.2 * f z := by
    rw [show f z = _ from rfl,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      wave_norm,one_pow,Complex.ofReal_one,one_mul]
  have hc := Represent.unshifted F.cost hU f ha
  rw [Fintype.card_sum,Fintype.card_fin] at hc
  refine ⟨_,hc,?_⟩
  intro z r
  let a := Represent.outer F.check ((z.1,z.2,0),r)
  rw [mul_one,← address,← mul_sub,norm_mul,wave_norm,one_mul,
      ← one_mul (‖f a - residue w a‖), ← wave_norm a.1 a.2,← norm_mul,mul_sub,← ha,wave_norm]
  exact he a

def response (F : Seed.Family k C R) (w : ℕ) (L : ℝ) (z : G × G) :=
  Residual.inner (Mask.translate F) F (outerAngles F w 0 z.2) L z.1

def sharedCost (m g k r : ℕ) := 2*g + k*(371*m+8) + 6*(k*m) + m*r

theorem correlate {U : Sq ((G × G) × P)} {r : (G × G) → P → ℂ} {L ε : ℝ}
    (hu : Compiles U g) (he : 0 ≤ ε)
    (hr : ∀ z i, U (z,i) (z,zeros P) = wave z.1 z.2 * r z i)
    (h : ∀ z, ∑ i, ‖r z i - Transfer.perturbed F (outerAngles F w 0 z.2) L
        (fun _ => 1) i z.1‖^2 ≤ ε^2) :
    ∃ V : Sq (G × G), Compiles V (sharedCost m g k (Fintype.card R)) ∧
      ∀ a, ‖V a a - wave a.1 a.2 * response F w L a‖ ≤ 2*ε := by
  let f (y : G) (i : P) (x : G) := r (x,y) i
  have hc := Represent.correlation f id hu (fun x y i => hr (x,y) i)
  simp only [width_array,width_bool,width_word,Fintype.card_fin,mul_one] at hc
  refine ⟨_,hc,?_⟩
  intro a
  rw [diagonal_apply_eq,id_eq,← mul_sub,norm_mul,wave_norm,one_mul]
  apply Represent.shared_stable _ _ he _ a.1
  · intro x
    simpa only [hr,norm_mul,wave_norm,one_mul] using Represent.transcript_norm hu (x,a.2)
  · exact Mask.accepted_norm F _ L
  · intro x
    simpa only [Transfer.perturbed,one_mul,Family.accepted,Family.twist] using h (x,a.2)

def finalCost (w d m c g k r : ℕ) :=
  cost w d m (k+r) + g + 1200*(c*k+k+r+1)*(m+1)

theorem second {V : Sq (G × G)} {L : ℝ} (hv : Compiles V g)
    (he : ∀ a, ‖V a a - wave a.1 a.2 * response F w L a‖ ≤ 2*(1/(2:ℝ)^d)) :
    ∃ f : (G × G × G) × W m R → ℂ,
      Compiles (diagonal f) (finalCost w d m C g k (Fintype.card R)) ∧ ∀ z r,
        ‖f (z,r) - wave z.1 z.2.1 * (signal F w z.1 z.2.1 z.2.2 (Mask.planes r) *
          secondFactor F F w L z.2.2 (Mask.planes r))‖ ≤ 1/(2:ℝ)^d + 2*(1/(2:ℝ)^d) := by
  obtain ⟨U,hU,h⟩ := compile w d (Fin k ⊕ R) m
  obtain ⟨f,hf,herr⟩ := Represent.mask_approx F.cost hU hv (residue w)
    (response F w L) (residue_norm w) h he
  rw [Fintype.card_sum,Fintype.card_fin] at hf
  refine ⟨f,hf,?_⟩
  rintro ⟨x,y,z⟩ r
  simp only [← address,secondFactor,innerAngles,Mask.translate_words]
  exact herr ((x,y,z),r)

end UnitaryQFT.Product.Band
