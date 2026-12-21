import UnitaryQFT.Classical.GraphPorts

/-! Cardinalities of the actual finite search spaces. For each graph
we count the candidate itself and every rectangle test. For a table
we count the candidate and every vector test in its two conditions.
These are counts of candidates and tests, not primitive bit operations. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product.Cyclic

abbrev Rect (p n : ℕ) := Fin 5 × Subset p n × Subset p n
abbrev Probe (M b r : ℕ) :=
  (Fin 5 × (Fin r → ZMod M)) ⊕ (Ports b → ZMod M)

def graphTests (p b n : ℕ) [NeZero p] :=
  Fintype.card (Config p b n) * (1 + Fintype.card (Rect p n))

def tableTests (M b r : ℕ) [NeZero M] :=
  Fintype.card (Table b r) * (1 + Fintype.card (Probe M b r))

def D (b : ℕ) := Fintype.card (Ports b)

variable {n p b r M : ℕ} [NeZero p] [NeZero M]

theorem graph_count (p b n : ℕ) [NeZero p] :
    graphTests p b n = (n.factorial ^ D b * (p^n)^D b) *
      (1+5*(2^(n*p)*2^(n*p))) := by
  simp only [graphTests,Config,Rect,Subset,D,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_fin,Fintype.card_finset,ZMod.card]

theorem table_count (M b r : ℕ) [NeZero M] :
    tableTests M b r = (2^r)^D b * (1+(5*M^r+M^D b)) := by
  simp only [tableTests,Table,Probe,D,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_sum,ZMod.card]

theorem graph_bound (hn : n ≤ 2^p) (hp : 0 < n*p) (b : ℕ) :
    graphTests p b n ≤ 2^((2*D b+5)*(n*p)) := by
  rw [graph_count]
  have h₁ : n.factorial ^ D b ≤ 2^(D b*(n*p)) := by
    refine le_trans (Nat.pow_le_pow_left ((Nat.factorial_le_pow n).trans
      (Nat.pow_le_pow_left hn n)) (D b)) ?_
    rw [←pow_mul,←pow_mul]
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

theorem table_bound (hm : M ≤ 2^p) (b r : ℕ) :
    tableTests M b r ≤ 2^((r*D b+3+(r+D b))*p) := by
  rw [table_count]
  have h₁ : (2^r)^D b ≤ 2^((r*D b)*p) := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  have h₂ : 1+(5*M^r+M^D b) ≤ 2^((3+(r+D b))*p) := by
    have hu : M^r ≤ 2^((r+D b)*p) := by
      rw [mul_comm _ p,pow_mul]
      exact (Nat.pow_le_pow_left hm _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_add_right _ _))
    have hv : M^D b ≤ 2^((r+D b)*p) := by
      rw [mul_comm _ p,pow_mul]
      exact (Nat.pow_le_pow_left hm _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_add_left _ _))
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3+(r+D b)*p ≤ (3+(r+D b))*p by rw [add_mul 3]; have := NeZero.pos p; omega))
    rw [pow_add]
    have h : 0 < 2^((r+D b)*p) := by positivity
    omega
  rw [add_assoc,add_mul,pow_add]
  exact Nat.mul_le_mul h₁ h₂

end UnitaryQFT.Preprocessing.Graph
