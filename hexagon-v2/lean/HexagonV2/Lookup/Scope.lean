import HexagonV2.Lookup.Audit

/-!
# Counting all reports of a sort

There is one report per layer plus the input. The same formula
bounds gate count and description length after replacing the total
number of positions by the number of occupied ones.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def scope (m n u : ℕ) := (m+1)*n*(u+1)

theorem scope_bound (hm : m ≤ (u+1)^2) (n : ℕ) :
    scope m n u ≤ 2*n*(u+1)^3 := by
  have hh : m+1 ≤ 2*(u+1)^2 := by
    have : 0 < (u+1)^2 := by positivity
    omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hh)).trans_eq (by ring)

theorem scope_scale (hm : m ≤ (u+1)^2) (hk : k ≤ u) :
    Scale (scope m (2^k) u) (u+1) := by
  refine ⟨by unfold scope; positivity,by omega,?_⟩
  apply (scope_bound hm _).trans
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    (Nat.pow_le_pow_left (show u+1 ≤ 2^u from Nat.lt_two_pow_self) 3)
  rw [← pow_mul,← pow_add] at ht
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 2 ht).trans
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scope_rows (hn : 0 < n) (m u : ℕ) : m+1 ≤ scope m n u :=
  (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem scope_slots (n m u : ℕ) : n*(u+1) ≤ scope m n u := by
  rw [scope,mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by omega)

omit [Fintype A] [DecidableEq A] in
theorem scope_width (m n : ℕ) (ha : width A ≤ u) :
    width (States A n m) ≤ 1*scope m n u := by
  rw [width_states,one_mul,scope]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype A] in
theorem trial_width (G : Guess A n u c) (m : ℕ) :
    width (Trial G m) ≤ c*scope m n u := by
  rw [width_array,Fintype.card_fin]
  exact (Nat.mul_le_mul_left (m+1) G.width_le).trans_eq (by unfold scope; ring)

omit [Fintype A] in
theorem pins_price (G : Guess A n u c) (ls : Layers A n b) (x : Table A n) :
    price (pins G ls x) ≤ c*scope ls.length (population x) u := by
  rw [price_array]
  calc
    _ ≤ ∑ _ : Fin (ls.length+1), c*population x*(u+1) := by
      apply sum_le_sum
      intro i _
      have h := G.price_le (trace ls (trim x) i)
      rw [population_perm (trace_perm _ _ _),population_trim] at h
      exact h
    _ = _ := by simp [scope]; ring

theorem expand_cost (G : Guess A n u c) (hn : 0 < n)
    (hs : Scale (scope m n u) (u+1)) :
    Cost (scope m n u) (u+1) (11*c+170) (expand G m) := by
  let I := Fin (m+1)
  have hc := (Switch.fanout (m+1)).tensor (Computes.copy (Trial G m))
  have hw := (split_layout I (Table A n) (Bool × G.Coins)).trans
    ((Wiring.refl _).prod (split_layout _ _ _))
  have hp := ((hc.output (split_layout I Bool G.Coins).symm).seq
    (G.computes.rows I)).output hw
  have hm := scope_rows hn m u
  apply Cost.of_comp hp
  · have ht := trial_width G m
    have hg : Fintype.card I * (c*n*(u+1)) = c*scope m n u := by
      rw [Fintype.card_fin]; unfold scope; ring
    rw [hg,add_mul,mul_assoc]
    omega
  · have ht := hs.clog (c:=1) (by rwa [one_mul] : m+1 ≤ 1*scope m n u)
    ring_nf at ht ⊢
    omega

end HexagonV2.Lookup
