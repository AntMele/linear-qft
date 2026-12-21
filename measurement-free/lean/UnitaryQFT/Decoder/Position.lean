import UnitaryQFT.Decoder.Model

/-!
A position stores the positive-degree coefficients of a matrix polynomial
with constant term one, through degree t(t+1). Restricting the product to
these coordinates implements right multiplication modulo X^(t(t+1)+1).
-/
noncomputable section
namespace UnitaryQFT.Voting
open Polynomial Decoder Finset

variable {t : ℕ}

def point (i : Position t) : Polynomial4 :=
  1 + ∑ k, monomial (k.val+1) (i k)

def act (i : Position t) (f : Polynomial4) : Position t :=
  fun k => (point i * (1+f)).coeff (k.val+1)

theorem point_zero (i : Position t) : (point i).coeff 0 = 1 := by
  simp [point,finset_sum_coeff,coeff_monomial]

theorem point_coeff (i : Position t) (k : Fin (t*(t+1))) :
    (point i).coeff (k.val+1) = i k := by
  rw [point,coeff_add,coeff_one,if_neg (Nat.succ_ne_zero _),zero_add,finset_sum_coeff,
    sum_eq_single k]
  · exact coeff_monomial_same _ _
  · intro j _ hj
    rw [coeff_monomial,if_neg]
    exact fun h => hj (Fin.ext (Nat.succ.inj h))
  · simp

theorem point_unique {i j : Position t}
    (h : X^(t*(t+1)+1) ∣ point i - point j) : i = j := by
  funext k
  have he := X_pow_dvd_iff.mp h _ (Nat.succ_lt_succ k.isLt)
  rw [coeff_sub,point_coeff,point_coeff] at he
  exact sub_eq_zero.mp he

theorem act_congr (i : Position t) {f : Polynomial4} (hf : f.coeff 0 = 0) :
    X^(t*(t+1)+1) ∣ point i * (1+f) - point (act i f) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub,sub_eq_zero]
  cases n with
  | zero => simp [coeff_mul,point_zero,hf]
  | succ n => exact (point_coeff (act i f) ⟨n,Nat.lt_of_succ_lt_succ hn⟩).symm

theorem act_zero (i : Position t) : act i 0 = i := by
  funext k
  simp only [act,add_zero,mul_one,point_coeff]

theorem act_mul (i : Position t) {f g h : Polynomial4}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) (hh : h.coeff 0 = 0)
    (hm : (1+f)*(1+g) = 1+h) : act (act i f) g = act i h := by
  have he := path_cons _ _ _ _ _ (act_congr i hf) (act_congr (act i f) hg)
  rw [hm] at he
  apply point_unique
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (act_congr i hh) he

theorem act_inj (i : Position t) {f g : Polynomial4}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) (df : f.natDegree ≤ t) (dg : g.natDegree ≤ t)
    (h : act i f = act i g) : f = g := by
  have he := act_congr i hf
  rw [h] at he
  have hu := cancel_start _ _ _ _ (point_zero i) he (act_congr i hg)
  rw [add_sub_add_left_eq_sub,X_pow_dvd_iff] at hu
  ext1 n
  by_cases hn : n ≤ t
  · have hh := hu n (Nat.lt_succ_of_le (hn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))))
    rwa [coeff_sub,sub_eq_zero] at hh
  · rw [coeff_eq_zero_of_natDegree_lt (df.trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (dg.trans_lt (lt_of_not_ge hn))]

theorem act_free (i : Position t) {f : Polynomial4} (hf : f.coeff 0 = 0)
    (hd : f.natDegree ≤ t) (h : act i f = i) : f = 0 :=
  act_inj i hf (coeff_zero _) hd (by simp) (h.trans (act_zero i).symm)

end UnitaryQFT.Voting
