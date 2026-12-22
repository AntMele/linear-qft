import UnitaryQFT.Crossing.Ratio

/-! Each sample specifies the control word, the sign, the bin and the position in that bin. Both conjugate kernels use this same sample. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


abbrev Point (p q : ℕ) := Word q × Bool × Word p × Word q

def level (u : Point p q) := u.2.2.1.val
def magnitude (u : Point p q) := 2^level u + u.2.2.2.val%2^level u
def valid (u : Point p q) := level u < q ∧ allowed q u.2.1 (magnitude u)
instance (u : Point p q) : Decidable (valid u) := by unfold valid;infer_instance

noncomputable section

def rotor (u : Point p q) := root u.1 (residue q u.2.1 (magnitude u))
def rate (u : Point p q) := if valid u then ratio p (level u) q (rotor u) else 0
def lead (u : Point p q) := leading p (level u) q (rotor u)
def fee (u : Point p q) : ℂ := (quota q (magnitude u):ℂ)/2^price p (level u)

def mass (u : Point p q) := if valid u then fee u * (lead u * conj (lead u)) else 0
def value (u : Point p q) := mass u / (1-rate u) / (1-conj (rate u))

theorem rate_bound (even : q/2+q/2=q) (u : Point p q) :
    ‖rate u‖ ≤ 1/(2^p:ℝ)^2 := by
  by_cases h : valid u
  · rw [rate,if_pos h]
    exact ratio_le even u.1 h.1 (Nat.le_add_right _ _) h.2
  · simp [rate,h]

theorem rate_lt (even : q/2+q/2=q) (hp : 0 < p) (u : Point p q) :
    ‖rate u‖ < 1 := by
  have hh : 1 < (2:ℝ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  exact (rate_bound even u).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

theorem fee_bound (u : Point p q) : ‖fee u‖ ≤ 1 := by
  rw [fee,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_ofNat,div_le_one (by positivity)]
  exact_mod_cast quota_le (Nat.mod_lt _ (by positivity)) p q

theorem mass_bound (u : Point p q) : ‖mass u‖ ≤ 1 := by
  have hl : ‖lead u‖ ≤ 1 := leading_le _ _ _ (norm_turn _)
  rw [mass]
  split
  · rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (fee_bound _) (by positivity) (mul_le_one₀ hl (norm_nonneg _) hl)
  · simp

theorem real_square (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.sq_norm]

theorem value_eq (even : q/2+q/2=q) (hp : 0 < p) (hl : 4*p+3 ≤ q/2)
    (u : Point p q) (hi : level u < q) :
    value u / 2^level u / 2^debit p q = if allowed q u.2.1 (magnitude u) then
      (contribution u.1 (residue q u.2.1 (magnitude u)):ℂ) else 0 := by
  by_cases h : allowed q u.2.1 (magnitude u)
  · have hv : valid u := ⟨hi,h⟩
    have hr := rate_lt even hp u
    rw [rate,if_pos hv] at hr
    rw [if_pos h,distance even (by omega) h,Complex.ofReal_mul,real_square]
    have he : lead u / (1-rate u) / 2^excess p (level u) = shortMean (2^q) (rotor u) := by
      rw [rate,if_pos hv]
      exact fraction hi hr
    change _ = _ * (shortMean (2^q) (rotor u) * conj (shortMean (2^q) (rotor u)))
    rw [←he]
    rw [value,mass,if_pos hv,fee]
    have hc := coefficient hl (level u) (magnitude u)
    simp only [map_div₀,map_sub,map_one,map_pow,map_ofNat]
    calc
      _ = ((quota q (magnitude u):ℂ)/2^price p (level u)/2^level u/2^debit p q) *
          (lead u * conj (lead u))/(1-rate u)/(1-conj (rate u)) := by ring
      _ = _ := by rw [hc];ring
  · simp [value,mass,valid,h]

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
