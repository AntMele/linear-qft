import UnitaryQFT.Calibration.Axes
import UnitaryQFT.Classical.SelectSeed

/-! Classical generation of the local loss polynomial in Appendix D.
The seed gate list is the only input beyond the size parameters. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT LinearQFT.Circuit Exact Finset Matrix Encoding Product Shifts
open scoped ComplexConjugate

variable {s n d g : ℕ}

structure Local (s : ℕ) where
  entries : Data s
  den : ℕ
  coeff : Poly s

def localMean (C p j : ℕ) (gs : List (Gate n)) :
    Run.Charged (Local (subword (Seed.exponent C) p)) :=
  let R := Seed.finish C p gs j
  let V := tab (32^j * Seed.precision C p) R.out.1
  ⟨⟨R.out.1,R.out.2,V.out⟩,R.cost+V.cost⟩

namespace Local

def amplitude (L : Local s) := value L.entries L.den
def loss (L : Local s) := residual L.entries L.den
def scale (L : Local s) := L.den + 2*s
def mean (L : Local s) := eval L.coeff L.scale

structure Valid (L : Local s) (B g v : ℕ) : Prop where
  exact_block : Compiles (matrix L.amplitude) g
  axis : ∀ x, L.amplitude x 0 = 1 ∧ L.amplitude 0 x = 1
  contraction : Stable L.entries L.den
  accuracy : ∀ x y, ‖L.amplitude x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B)
  polynomial : L.coeff = collect L.entries
  scale_le : L.scale ≤ v
  bits : 3 ≤ s

variable {L : Local s} {B v : ℕ}

theorem Valid.mean_eq (h : L.Valid B g v) :
    L.mean = Batch.coefficient L.loss 0 := by
  rw [mean,h.polynomial,scale,Calibration.mean_eq h.bits]
  rfl

theorem Valid.mean_norm (h : L.Valid B g v) : ‖L.mean‖ ≤ 1 := by
  rw [h.mean_eq]
  exact Batch.mean_bound L.loss (residual_norm h.contraction)

theorem Valid.loss_le (h : L.Valid B g v) :
    ‖1-L.mean‖ ≤ 1/(2:ℝ)^(16*B) := by
  rw [mean,h.polynomial]
  exact mean_bound h.bits h.accuracy

theorem Valid.mass_le (h : L.Valid B g v) : mass L.coeff L.scale ≤ 4 := by
  rw [h.polynomial]
  exact mean_mass h.contraction

theorem Valid.abs_le (h : L.Valid B g v) : ∑ i, |L.coeff i| ≤ (2:ℤ)^(v+2) := by
  rw [h.polynomial]
  refine (collect_l1 h.contraction).trans ?_
  rw [pow_add (2:ℤ) v 2, mul_comm ((2:ℤ)^v)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h.scale_le)
    (by norm_num)

end Local

theorem subword_min {C p : ℕ} (hp : 16*divisor C ≤ p+1) :
    16 ≤ subword C p := by
  have h₀ : 16 ≤ (p+1)/divisor C := (Nat.le_div_iff_mul_le (divisor_pos _)).mpr hp
  have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^4 ≤ (p+1)/divisor C from h₀)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h₁

theorem linear_iterations {k : ℕ} (hs : 1 ≤ s) (hg : g ≤ k*s) (j : ℕ) :
    iterations s g j ≤ iterations 1 k j * s := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [iterations,iterations]
    simp only [add_mul,mul_assoc,mul_one]
    omega

theorem linear_cost {k : ℕ} (hs : 1 ≤ s) (hg : g ≤ k*s) (j : ℕ) :
    cost s g j ≤ cost 1 k j * s := by
  have := linear_iterations hs hg j
  simp only [cost,testCost,add_mul,mul_assoc,mul_one]
  omega

def rate (C j : ℕ) := 32^j*(4*C+1)
def multiplier (C j : ℕ) := cost 1 (4*C) j

theorem precision_eq (C p j : ℕ) : 32^j * Seed.precision C p = rate C j * (p+1) := by
  unfold Seed.precision rate
  ring

theorem local_valid (C p j : ℕ) (gs : List (Gate n))
    (hp : 16*divisor (Seed.exponent C) ≤ p+1) {B : ℕ}
    (hn : 2*subword (Seed.exponent C) p ≤ n)
    (hn' : n ≤ C*subword (Seed.exponent C) p)
    (hg : gs.length ≤ C*subword (Seed.exponent C) p)
    (hf : let R := Seed.finish C p gs j
          Fits R.out.1 R.out.2 (32^j * Seed.precision C p))
    (he : let R := Seed.finish C p gs j
          ∀ x y, ‖value R.out.1 R.out.2 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B)) :
    (localMean C p j gs).out.Valid B (multiplier C j * subword (Seed.exponent C) p)
      ((rate C j+2)*(p+1)) := by
  have hs := subword_min hp
  have hs' : subword (Seed.exponent C) p ≤ p+1 :=
    (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans (subword_bounds (by omega :
      2*divisor (Seed.exponent C) ≤ p+1)).2.1
  refine ⟨(finish_block C p gs j hn).mono (linear_cost (by omega) ?_ j),?_,
    stable_finish C p gs j,he,tab_out _ _,?_,by omega⟩
  · rw [mul_assoc]; omega
  · simp [Local.amplitude,localMean,Seed.finish_out,value,Seed.axisCell_val]
  · have hd := hf.den
    rw [precision_eq] at hd
    simp only [Local.scale,localMean,add_mul]
    omega

end UnitaryQFT.Preprocessing.Calibration
