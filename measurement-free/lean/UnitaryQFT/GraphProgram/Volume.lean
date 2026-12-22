import UnitaryQFT.GraphProgram.Bounds

/-! Count every graph and rectangle, including duplicate presentations of a permutation, and every binary table and vector probe. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

variable {p n M b r : ℕ} [NeZero p] [NeZero M]

def graphCount (p b n : ℕ) [NeZero p] :=
  (candidates p b n).length * (1+(rectangles p n).length)

def checks (M p n b r : ℕ) [NeZero M] [NeZero p] :=
  graphCount p b n + (tables b r).length * (1 + (probes M b r).length)

theorem volume_eq (b r n : ℕ) :
    checks M p n b r = graphCount p b n + tableTests M b r := by
  simp [checks,table_count]

theorem graph_budget (hn : n ≤ 2^p) (hp : 0 < n*p) (b : ℕ) :
    graphCount p b n ≤ 2^((3*D b+5)*(n*p)) := by
  rw [graphCount,candidates_size,rectangles_size]
  have h₁ : (n^n*n^n)^D b ≤ 2^((2*D b)*(n*p)) := by
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hn n)
      (Nat.pow_le_pow_left hn n)) (D b)) ?_
    rw [←pow_mul,←pow_add,←pow_mul]
    exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))
  have h₂ : (p^n)^D b ≤ 2^(D b*(n*p)) := by
    refine le_trans (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : p ≤ 2^p) n) (D b)) ?_
    rw [←pow_mul,←pow_mul]
    exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))
  have h₃ : 1+5*(2^(n*p)*2^(n*p)) ≤ 2^(5*(n*p)) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3+(n*p+n*p) ≤ 5*(n*p) by omega))
    rw [pow_add,pow_add]
    have h : 0 < 2^(n*p)*2^(n*p) := by positivity
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans
  rw [←pow_add,←pow_add]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))

def exponent (b r : ℕ) := (3*D b+5)+(r*D b+3+(r+D b))+1

theorem checks_le (hn : 0 < n) (hm : M ≤ 2^p) (ht : n ≤ 2^p) (b r : ℕ) :
    checks M p n b r ≤ 2^(exponent b r*(n*p)) := by
  have hp := NeZero.pos p
  have hw := Nat.mul_pos hn hp
  have hh := Nat.le_mul_of_pos_left p hn
  rw [volume_eq,exponent]
  generalize ha : 3*D b+5 = a
  generalize hc : r*D b+3+(r+D b) = c
  have h₁ := graph_budget ht hw b
  have h₂ := table_bound hm b r
  rw [ha] at h₁
  rw [hc] at h₂
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (a+c)*(n*p)+1 ≤ (a+c+1)*(n*p) by rw [add_mul _ 1,one_mul];omega))
  rw [pow_succ',two_mul]
  exact Nat.add_le_add (h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    (h₂.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_add_left _ _) hh)))

end UnitaryQFT.Preprocessing.Graph.Program
