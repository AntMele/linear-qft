import UnitaryQFT.Decoder.Code

/-! Parameters for the recursive protection of the checks. The final
level has fewer than two groups and uses a repetition code. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff

variable {R : Type} [Fintype R] [DecidableEq R] {k l t n L r : ℕ}

def places (y : R → ZMod 2) := univ.filter fun i => y i ≠ 0
def fromPlaces (Y : Finset R) (i : R) : ZMod 2 := if i ∈ Y then 1 else 0

theorem places_back (y : R → ZMod 2) : fromPlaces (places y) = y := by
  funext i
  simp [fromPlaces,places]
  generalize y i = b
  fin_cases b <;> decide

theorem places_add (y z : R → ZMod 2) : places (y+z) = places y ∆ places z := by
  ext i
  simp only [places,mem_filter,mem_univ,true_and,Pi.add_apply,mem_symmDiff,ne_eq,not_not]
  generalize y i = a
  generalize z i = b
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem available_checks (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      Nonempty (Checks k I R) := by
  classical
  obtain ⟨I,R,fi,di,fr,enc,dec,hi,hr,he,hp⟩ := group_code ht hk hkt
  refine ⟨I,R,fi,di,fr,inferInstance,hi,hr,
    ⟨fun X => places (enc X),fun Y => dec (fromPlaces Y),?_,?_⟩⟩
  · intro X E
    simp only [he,places_add]
  · intro P hP
    simpa only [places_back] using hp P hP

/-- All padded groups at one level have total length at most 3n/2.
Their first-scale checks occupy at most half of the original length. -/
theorem group_sizes (hL : 0 < L) (hn : 2*L ≤ n) (hr : 256*r = 81*L) :
    ∃ g : ℕ, n ≤ g*L ∧ g*r < n ∧ g*L + 3*(g*r) ≤ 3*n := by
  let g := (n+L-1)/L
  have ha : n ≤ g*L := by
    have := Nat.mod_add_div (n+L-1) L
    rw [Nat.mul_comm L] at this
    have := Nat.mod_lt (n+L-1) hL
    unfold g
    omega
  have hb : g*L ≤ n+L-1 := Nat.div_mul_le_self _ _
  have he : 256*(g*r) = 81*(g*L) := by
    rw [Nat.mul_left_comm 256,hr,Nat.mul_left_comm]
  exact ⟨g,ha,by omega,by omega⟩

theorem sizes (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ t l : ℕ, 1 ≤ t ∧ k ≤ 2^(2^t) ∧ k ≤ 2^l ∧
      2 * 2^(128*(t*(t+1))) * (2*l+1)^2 ≤ k := by
  let l := Nat.clog 2 k
  let t := Nat.clog 2 l
  have hl : 2 ≤ l := by
    by_contra! h
    have : t = 0 := Nat.clog_of_right_le_one (by omega) _
    change 20 ≤ t at ht
    omega
  have hk' : k ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hl' : l ≤ 2^t := Nat.le_pow_clog (by decide) _
  have h₁ : 2^(t-1) < l := Nat.pow_pred_clog_lt_self (by decide) hl
  have h₂ : 2^(l-1) < k := Nat.pow_pred_clog_lt_self (by decide) hk
  change 20 ≤ t at ht
  exact ⟨t,l,by omega,hk'.trans (Nat.pow_le_pow_right (by decide) hl'),hk',
    terminal_size ht hl' ((Nat.pow_le_pow_right (by decide) (by omega)).trans h₂.le) le_rfl⟩

end UnitaryQFT.Voting
