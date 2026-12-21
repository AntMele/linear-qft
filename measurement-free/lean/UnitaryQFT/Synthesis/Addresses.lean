import UnitaryQFT.Synthesis.Polynomial

/-! A binary index for the correction. Its width is bounded separately
from the cost of computing the tests controlled by this index. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Taylor
open scoped Matrix.Norms.L2Operator

variable {q r g l : ℕ}

def terms (q r : ℕ) := 3 * Taylor.order q r
abbrev Address (q r : ℕ) :=
  Word (40*(q*r)) → Option (Sequence (ResidualIndex q r) (terms q r))

def Good (p : Address q r) : Prop :=
  let T := residualTests q r
  ∀ i y x, ‖mean (beforeTest T p) (afterTest T p) i y x - poly T (terms q r) i y x‖ ≤
    1/(2:ℝ)^(3*(q*r))

theorem lengths (hp : 0 < q*r) :
    let m := Nat.clog 2 (2*(q*r))
    1 ≤ m ∧ 2*(q*r) ≤ 2^m ∧ 3*(q*r) ≤ m*terms q r ∧
      terms q r + 4*m*terms q r ≤ 30*(q*r) := by
  let m := Nat.clog 2 (2*(q*r))
  have hm : 1 ≤ m := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have he : m ≤ q*r := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h := Nat.lt_two_pow_self (n := q*r-1)
    rw [show (2:ℕ)^(q*r) = 2^(q*r-1)*2 by rw [←pow_succ, Nat.sub_add_cancel hp]]
    omega
  have hh : m * degree q r m ≤ q*r + m - 1 := Nat.mul_div_le _ _
  have hl := degree_bound q r hm
  have hd : m * terms q r = 3*(m*degree q r m) := by
    change m * (3 * degree q r m) = _
    ring
  have hs := Nat.le_mul_of_pos_left (terms q r) hm
  refine ⟨hm,Nat.le_pow_clog (by decide : 1 < 2) _,?_,?_⟩
  · rw [hd]; omega
  · change terms q r + 4*m*terms q r ≤ _
    rw [Nat.mul_assoc,hd]
    omega

theorem good_exists (even : q/2+q/2 = q) (hp : 0 < q*r)
    (wide : 256 * Nat.clog 2 (2*(q*r)) ≤ q) : ∃ p : Address q r, Good p := by
  obtain ⟨hm,hs,_,hd⟩ := lengths hp
  have hcard := (count_sequences (q:=q) (r:=r) (by omega) hm (terms q r)).trans
    (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨p,hp'⟩ := samples (residualTests q r) (residual_budget hp wide even)
    (terms q r) (40*(q*r))
  refine ⟨p,fun i y x => (hp' i y x).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hreal : (Fintype.card (Sequence (ResidualIndex q r) (terms q r)) : ℝ) ≤
      2^(30*(q*r)) := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hreal (by positivity)).trans ?_
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem good_mean (even : q/2+q/2 = q) (hp : 0 < q*r)
    (wide : 256 * Nat.clog 2 (2*(q*r)) ≤ q) {p : Address q r}
    (h : Good p) (hl : l ≤ q*r) :
    let T := residualTests q r
    ∀ i y x, ‖mean (beforeTest T p) (afterTest T p) i y x -
      correction (residual q r) i y x‖ ≤ 1/(2:ℝ)^(q*r+l) := by
  obtain ⟨hm,hs,hd,_⟩ := lengths hp
  have hr : r ≤ q*r := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)
  intro T i y x
  have he := poly_error even hm (by omega : r ≤ 2^Nat.clog 2 (2*(q*r))) wide hd i y x
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h i y x) he).trans ?_)
  rw [←add_div,one_add_one_eq_two,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Here the two diagonals are actual tests on finite words. The
hypotheses charge their lookup circuitry, including all scratch bits. -/
def Lookups (q r g : ℕ) : Prop :=
  let T := residualTests q r
  ∃ p : Address q r, Good p ∧ Compiles (diagonal (beforeTest T p)) g ∧
    Compiles (diagonal (afterTest T p)) g

theorem of_lookups (even : q/2+q/2 = q) (hp : 0 < q*r)
    (wide : 256 * Nat.clog 2 (2*(q*r)) ≤ q) (hl : l ≤ q*r)
    (h : Lookups q r g) : Tests (residual q r) (g+40*(q*r)) l := by
  obtain ⟨p,hp',ha,hb⟩ := h
  exact from_samples ha hb (good_mean even hp wide hp' hl)

end UnitaryQFT.Correction
