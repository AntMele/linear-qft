import UnitaryQFT.GraphProgram.Book

/-! Build all levels from the seed width alone. The scale k is fixed once for the whole family. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Fixed Exact.Run Filter

def modulus (s : ℕ) := 2^(places s)-2+1
instance (s : ℕ) : NeZero (places s) := ⟨(places_pos s).ne'⟩
instance (s : ℕ) : NeZero (modulus s) := ⟨Nat.succ_ne_zero _⟩

theorem mod_eq (s : ℕ) : modulus s+1 = 2^(places s) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (places_pos s)
  unfold modulus
  omega

structure Plan (p k : ℕ) where
  a : ℕ
  j : ℕ
  stages : Book p k a j

/-- Two nested scans of at most 800s+1 candidates, with shifts,
integer logarithms and comparisons. When the search succeeds, the
powers in the size tests have at most 2k + 800s + 1 bits up to
a constant factor. The charge includes forming the modulus. -/
def setup (s k : ℕ) := 2^24*((k+1)*(800*s+1))^8

def plan (s k : ℕ) : Charged (Plan (places s) k) :=
  let u := params s k
  let a := base k u.1
  let v := generate (modulus s) (places s) k a u.2
  ⟨⟨a,u.2,v.out⟩,v.cost + setup s k⟩

def budget (k : ℕ) := 1600+slope k*800 + (24+8*(k+1+801)) + 1

theorem setup_le (s k : ℕ) (hs : 1 ≤ s) :
    setup s k ≤ 2^((24+8*(k+1+801))*s) := by
  have h := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=k+1)).le
    (Nat.lt_two_pow_self (n:=800*s+1)).le
  rw [←pow_add] at h
  apply (Nat.mul_le_mul_left (2^24) (Nat.pow_le_pow_left h 8)).trans
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_right k hs
  simp only [add_mul,mul_assoc]
  omega

theorem depth_le {s k a j : ℕ} (hk : 0 < k) (ha : 0 < a) (h : Good s k a j) :
    (generate (modulus s) (places s) k a j).cost ≤ 2^((1600+slope k*800)*s) := by
  obtain ⟨ht,hu⟩ := limits hk h
  have hm := mod_eq s
  apply (cost_depth k a j (by omega : modulus s ≤ 2^(places s)) ha ht).trans
  have hj : j ≤ span a j := by
    have := Nat.le_mul_of_pos_left (2^j) (show 0 < 2*a by omega)
    have h' := Nat.lt_two_pow_self (n:=j)
    unfold span half
    omega
  have hv := hj.trans (Nat.le_mul_of_pos_right _ (places_pos s))
  rw [add_mul, pow_add, mul_assoc (slope k)]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=2*j)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hu.le))

theorem plan_cost {k : ℕ} (hk : 0 < k) :
    ∀ᶠ s in atTop, Good s k (plan s k).out.a (plan s k).out.j ∧
      (plan s k).cost ≤ 2^(budget k*s) := by
  filter_upwards [sizes hk,eventually_ge_atTop 1] with s h hs
  refine ⟨h,?_⟩
  let t := (1600+slope k*800 + (24+8*(k+1+801)))*s
  have h₀ : (1600+slope k*800)*s ≤ t := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h₁ : (24+8*(k+1+801))*s ≤ t := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h₂ := (depth_le hk (base_pos _ _) h).trans (Nat.pow_le_pow_right (by decide) h₀)
  have h₃ := (setup_le s k hs).trans (Nat.pow_le_pow_right (by decide) h₁)
  apply (Nat.add_le_add h₂ h₃).trans
  rw [←mul_two,←pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  change t+1 ≤ (_+1)*s
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left hs t

end UnitaryQFT.Preprocessing.Graph.Program
