import UnitaryQFT.PiTable.TreeCost
import UnitaryQFT.PiTable.DivideCost
import UnitaryQFT.PiTable.Tail

/-! Compute two partial sums with three guard bits. The final right shift gives a table of 2^p fractional bits for π/4. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

def arc (p b : ℕ) : Charged ℕ :=
  let a := extent p p
  let z := tree p b p 0
  let w := multiply a z.out.odd z.out.scale
  let u := divide a z.out.num w.out (2^p+3)
  ⟨u.out,z.cost+w.cost+u.cost+4*scan (2^a)⟩

def compute (p : ℕ) : Charged ℕ :=
  let z := arc p 2
  let r := arc p 3
  ⟨(z.out+r.out) >>> 3,z.cost+r.cost+2*scan (2^p+3)⟩

theorem guard_bits (p : ℕ) : 2^p + 3 ≤ 2^extent p p := by
  have he := enough p
  rw [extent,pow_add]
  have : 0 < 2^p := by positivity
  nlinarith

theorem arc_bound (hb : 2 ≤ b) (hb' : b ≤ 3) (p : ℕ) :
    ((arc p b).out:ℝ) ≤ series b 0 (2^p)*2^(2^p+3) ∧
    series b 0 (2^p)*2^(2^p+3) ≤ ((arc p b).out:ℝ)+2 := by
  have h := root_spec hb hb' p
  have he := h.bounds hb
  have hd := divide_bound (h.num_le hb) h.fits h.positive.ne' (guard_bits p)
  rw [← h.equal,Node.value,arc]
  dsimp only
  rw [multiply_valid _ _ he.2.1 _ he.2.2]
  exact hd

theorem sum_bound (p : ℕ) :
    let s : ℝ := ((arc p 2).out:ℝ)+(arc p 3).out
    s ≤ π/4*2^(2^p+3) ∧ π/4*2^(2^p+3) ≤ s+8 := by
  intro s
  have h2 := arc_bound (b:=2) (by decide) (by decide) p
  have h3 := arc_bound (b:=3) (by decide) (by decide) p
  have hl := mul_le_mul_of_nonneg_right (combined (2^p)).1
    (by positivity : 0 ≤ (2:ℝ)^(2^p+3))
  have hu := mul_le_mul_of_nonneg_right (combined (2^p)).2
    (by positivity : 0 ≤ (2:ℝ)^(2^p+3))
  have htail : 2/(2:ℝ)^(4*2^p)*2^(2^p+3) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have : 0 < 2^p := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  unfold s
  constructor <;> linarith

theorem result (p : ℕ) :
    ((compute p).out:ℝ)/2^(2^p) ≤ π/4 ∧
    π/4 ≤ ((compute p).out:ℝ)/2^(2^p)+2/2^(2^p) := by
  obtain ⟨hl,hu⟩ := sum_bound p
  obtain ⟨ha,hb⟩ := shift_bounds 3 ((arc p 2).out+(arc p 3).out)
  rw [Nat.cast_add] at ha hb
  rw [pow_add _ (2^p) 3] at hl hu
  rw [←add_div,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  unfold compute
  dsimp only
  constructor <;> linarith

theorem fits (p : ℕ) : (compute p).out < 2^(2^p) := by
  have he := (result p).1.trans_lt (by linarith [Real.pi_lt_four] : π/4 < 1)
  rw [div_lt_one (by positivity)] at he
  exact_mod_cast he

end UnitaryQFT.Preprocessing.PiTable
