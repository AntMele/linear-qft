import UnitaryQFT.Crossing.Expectation

/-! Scaling a point by the reciprocal of 2 to the amount paid for it leaves room to choose two independent series lengths. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


structure Ready (p q : ℕ) : Prop where
  even : q/2+q/2 = q
  pos : 4 ≤ p
  room : 10*p+12 ≤ q/2
  rows : q ≤ 2^p

variable (h : Ready p q)

def amount (p q : ℕ) := gain p q - 2*p

include h
theorem Ready.pay : 2*p+6 ≤ amount p q := by
  have := h.room
  unfold amount gain debit
  omega

theorem Ready.returned : amount p q+2*p = gain p q := by
  have := h.room
  unfold amount gain debit
  omega

abbrev Draw (p q : ℕ) := Point p q × Word p × Word p

noncomputable section

def base (x : Draw p q) :=
  mass x.1 * (rate x.1 ^ x.2.1.val * conj (rate x.1) ^ x.2.2.val)

def scaled (x : Draw p q) := base x / 2^amount p q

def truncated (u : Point p q) :=
  value u * ((1-rate u ^ (2^p)) * (1-conj (rate u) ^ (2^p)))

omit h in
theorem finite {z : ℂ} (hz : ‖z‖ < 1) :
    avg (fun l : Word p => z ^ l.val) = (1-z^(2^p))/(1-z)/2^p := by
  have hn : 1-z ≠ 0 := by
    intro he
    rw [←sub_eq_zero.mp he,norm_one] at hz
    exact hz.false
  rw [full_avg (fun j => z^j),←geometric,mul_div_cancel_left₀ _ hn]

theorem for_point (u : Point p q) :
    avg (fun z : Word p × Word p => scaled (p:=p) (q:=q) (u,z)) =
      truncated u / 2^gain p q := by
  have hr := rate_lt h.even (by have := h.pos;omega) u
  have hc : ‖conj (rate u)‖ < 1 := by rwa [Complex.norm_conj]
  simp only [scaled,base,div_eq_mul_inv]
  rw [avg_last,avg_mul,avg_times (fun l : Word p => rate u^l.val)
    (fun l : Word p => conj (rate u)^l.val),finite hr,finite hc]
  rw [truncated,value,←h.returned,pow_add,mul_comm 2 p,pow_mul]
  ring

theorem scaled_avg : avg (scaled (p:=p) (q:=q)) = avg (truncated (p:=p) (q:=q))/2^gain p q := by
  rw [avg_pairs]
  simp only [for_point h,div_eq_mul_inv,avg_last]

theorem ratio_small (u : Point p q) : ‖rate u‖ ≤ 1/2 := by
  have hx : (2:ℝ) ≤ 2^p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by have := h.pos;omega : 1 ≤ p)
  exact (rate_bound h.even u).trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))

theorem value_bound (u : Point p q) : ‖value u‖ ≤ 4 := by
  have hl : 1/2 ≤ ‖1-rate u‖ := by
    have := norm_sub_norm_le (1:ℂ) (rate u)
    rw [norm_one] at this
    linarith [ratio_small h u]
  rw [value,norm_div,norm_div,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj,map_one,
    div_le_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  nlinarith [mass_bound u]
end

end Crossing

end UnitaryQFT.Preprocessing.Wired
