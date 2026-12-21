import UnitaryQFT.Bootstrap.Accept
import UnitaryQFT.Classical.SearchSize

/-! Exhaustion is used only at a width logarithmic in the seed width. A passing list exists by the unconditional gate theorem. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {s C : ℕ}

def hits (C s w : ℕ) :=
  (Search.enumerate (s+w) (C*s)).any (passes s w)

def space (C s : ℕ) :=
  ((List.range (C*s+1)).find? (hits C s)).getD 0

def small (C s : ℕ) : Source s :=
  let w := space C s
  ⟨w,Search.find (s+w) (C*s) (passes s w)⟩

theorem hits_iff (C s w : ℕ) :
    hits C s w = true ↔ ∃ gs : List (Gate (s+w)),
      gs.length ≤ C*s ∧ passes s w gs = true := by
  simp only [hits,List.any_eq_true,Search.mem_enumerate]

theorem selected (h : ∃ w ≤ C*s, hits C s w = true) :
    space C s ≤ C*s ∧ hits C s (space C s) = true := by
  unfold space
  cases hx : (List.range (C*s+1)).find? (hits C s) with
  | none =>
    obtain ⟨w,hw,hg⟩ := h
    exact False.elim ((List.find?_eq_none.mp hx _ (List.mem_range.mpr (by omega))) hg)
  | some w =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some hx)
    exact ⟨Nat.le_of_lt_succ this,List.find?_some hx⟩

theorem selected_spec (hs : 3 ≤ s) (he : 2 ∣ s) (h : ∃ w ≤ C*s, hits C s w = true) :
    (small C s).Spec C s := by
  obtain ⟨hw,hh⟩ := selected h
  obtain ⟨hg,hu⟩ := Search.find_spec ((hits_iff ..).mp hh)
  exact ⟨hw,hg,(criteria _ hs he).2 hu⟩

theorem candidates :
    ∃ C : ℕ, ∀ s ≥ 3, 2 ∣ s → ∃ w ≤ C*s, hits C s w = true := by
  obtain ⟨D,h⟩ := Generate.uniform
  refine ⟨D*5,fun s hs he => ?_⟩
  obtain ⟨ha,hg,_,hu,_⟩ := h s (by omega) (tests s) _ le_rfl
  have ht : s+tests s ≤ 5*s := by unfold tests;omega
  have hb : bits s (tests s) ≤ 5*s := (bit_range (by omega : 0 < s) _).2.trans
    ((add_comm _ _).le.trans ht)
  rw [mul_assoc]
  refine ⟨_,ha.trans (Nat.mul_le_mul_left _ hb),(hits_iff ..).mpr
    ⟨_,hg.trans ((Nat.mul_le_mul_left D ht).trans_eq (mul_assoc D 5 s).symm),(criteria _ hs he).1 ?_⟩⟩
  rw [line_eq]
  exact Near.mono ((operator_error_iff _ _ (by positivity)).mpr hu.joint)
    (div_le_self (by positivity) (by norm_num))

theorem generator : ∃ C : ℕ, ShortGenerator (small C) 4 C := by
  obtain ⟨C,h⟩ := candidates
  refine ⟨C,?_⟩
  rintro s k ⟨p,hp⟩ hk
  have hs : 3 ≤ s := by omega
  have he : 2 ∣ s := by
    cases p with
    | zero => simp at hp;omega
    | succ p => rw [hp,pow_succ];exact dvd_mul_left _ _
  obtain ⟨hw,hg,hu⟩ := selected_spec hs he (h s hs he)
  exact ⟨hw,hg,Near.mono hu (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

end UnitaryQFT.Preprocessing.Bootstrap
