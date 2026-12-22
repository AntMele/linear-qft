import UnitaryQFT.GraphProgram.Populate

/-! Bit cost of the two searches. The bound allows linear scans for a lookup in a row of point updates and for membership in a subset. No table lookup or integer product has unit cost. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

variable {M p n b r g T W : ℕ} [NeZero p] [NeZero M]

/-- At most W² entries (vertices times ports or rows times columns),
each with up to W index comparisons. This allowance also covers
checking the two inverse maps and comparing keys in the minimum pass.
All integer operations are charged at the schoolbook product rate. -/
def perRow (W : ℕ) := (128*W^3)*(128*(width W)^2)

def work (M p n b r g T : ℕ) [NeZero M] [NeZero p] :=
  let W := grade M p n b r g T
  let visits := graphRows p b n + tableRows M b r + checks M p n b r
  visits * perRow W

omit [NeZero M] in
theorem grade_bound (hn : 0 < n) (hm : M ≤ 2^p)
    (hw : W = grade M p n b r g T) :
    W ≤ 2^((D b+r+g+T+8196)*(n*p)) := by
  let a := D b+r+g+T+8192
  have hp := NeZero.pos p
  have hx := Nat.mul_pos hn hp
  have he : W = (n*p)+M+a := by unfold a;rw [hw];unfold grade;omega
  have h₁ : M ≤ 2^(n*p) := hm.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left p hn))
  have h₂ : n*p ≤ 2^(n*p) := Nat.lt_two_pow_self.le
  have h₃ : (n*p)+M+a ≤ 2^(a+(n*p)+2) := by
    have hu : 2^(n*p) ≤ 2^(a+(n*p)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    have hv := (Nat.lt_two_pow_self (n:=a)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a (n*p)))
    rw [pow_add _ _ 2]
    omega
  rw [he]
  refine h₃.trans (Nat.pow_le_pow_right (by decide) ?_)
  have ha := Nat.le_mul_of_pos_right a hx
  rw [show D b + r + g + T + 8196 = a+4 by unfold a;omega,add_mul]
  omega

omit [NeZero M] [NeZero p] in
theorem perRow_le (W : ℕ) : perRow W ≤ 2^20*W^5 := by
  have h : width W ≤ 8*W := Nat.mul_le_mul_left _ (digits_le W)
  rw [perRow]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 128
    (Nat.pow_le_pow_left h 2))).trans_eq (by ring)

def rate (b r g T : ℕ) := exponent b r + 6*(D b+r+g+T+8196)+25

theorem work_le (hn : 0 < n) (hb : 0 < b) (hm : M ≤ 2^p) (ht : n ≤ 2^p) (r g T : ℕ) :
    work M p n b r g T ≤ 2^(rate b r g T*(n*p)) := by
  let W := grade M p n b r g T
  let D₀ := D b+r+g+T+8196
  have hp := NeZero.pos p
  have h₀ : 0 < W := by unfold W grade;omega
  have h₁ : n*p ≤ W := by unfold W grade;omega
  have h₂ : D b ≤ W := by unfold W grade;omega
  have h₃ : r ≤ W := by unfold W grade;omega
  have ga := graph_rows_bound hn hb h₁ h₂
  have ta := table_rows_bound (M:=M) hb h₃ h₂
  have he : graphRows p b n + tableRows M b r + checks M p n b r ≤
      32*W*checks M p n b r := by
    rw [volume_eq]
    have hh : 2*W+1 ≤ 3*W := by omega
    have hg := ga.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
    have ht := ta.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
    have ha := Nat.le_mul_of_pos_left (graphCount p b n) h₀
    have hb' := Nat.le_mul_of_pos_left (tableTests M b r) h₀
    rw [mul_add,mul_assoc,mul_assoc]
    rw [mul_assoc 3] at hg ht
    omega
  have hw : W ≤ 2^(D₀*(n*p)) := grade_bound hn hm rfl
  calc
    _ ≤ 32*W*checks M p n b r*(2^20*W^5) := Nat.mul_le_mul he (perRow_le W)
    _ = checks M p n b r*W^6*2^25 := by ring
    _ ≤ 2^(exponent b r*(n*p))*(2^(D₀*(n*p)))^6*2^25 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (checks_le hn hm ht b r) (Nat.pow_le_pow_left hw _))
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change _ ≤ (exponent b r+6*D₀+25)*(n*p)
      rw [add_mul _ 25,add_mul (exponent b r),mul_assoc 6,mul_comm _ (6:ℕ)]
      have := Nat.mul_pos hn hp
      omega

end UnitaryQFT.Preprocessing.Graph.Program
