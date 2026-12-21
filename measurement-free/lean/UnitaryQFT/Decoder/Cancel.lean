import UnitaryQFT.Decoder.Pairing

/-!
Composition and cancellation of paths in the truncated polynomial ring.
We work with representatives throughout, so equality after truncation
means divisibility of the difference by the cutoff power of X.
-/

noncomputable section
namespace UnitaryQFT.Decoder
open Polynomial

private theorem reverse_inverse {R B : Type} [Monoid R] (f : B → R)
    (inv : ∀ b, f b * f b = 1) (xs : List B) :
    (xs.reverse.map f).prod * (xs.map f).prod = 1 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,List.map_cons,List.prod_cons,mul_assoc,← mul_assoc (f b),
      inv,one_mul,ih]

theorem cancel_paths {F B : Type} [Field F] [CharP F 2] {d : ℕ}
    (f : B → (M4 F)[X]) (inv : ∀ b, f b * f b = 1) (xs ys : List B)
    (h : X^(d+1) ∣ (xs.map f).prod - (ys.map f).prod) :
    X^(d+1) ∣ ((xs.reverse ++ ys).map f).prod - 1 := by
  rw [List.map_append,List.prod_append,← reverse_inverse f inv xs,← mul_sub]
  have h' : X^(d+1) ∣ (ys.map f).prod - (xs.map f).prod := by
    rw [← neg_sub]
    exact dvd_neg.mpr h
  obtain ⟨t,ht⟩ := h'
  refine ⟨(xs.reverse.map f).prod * t,?_⟩
  rw [ht,← mul_assoc,← mul_assoc,X_pow_mul]

theorem path_cons {F : Type} [Field F] {d : ℕ} (a b c f g : (M4 F)[X])
    (h : X^(d+1) ∣ a*f-b) (k : X^(d+1) ∣ b*g-c) :
    X^(d+1) ∣ a*(f*g)-c := by
  have he : a*(f*g)-c = (a*f-b)*g + (b*g-c) := by
    rw [sub_mul,mul_assoc]
    abel
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left h g) k

/-- Left cancellation uses the constant coefficient alone. At each
degree all terms with a positive power from a have already vanished. -/
theorem cancel_start {F : Type} [Field F] {d : ℕ} (a f g z : (M4 F)[X])
    (ha : a.coeff 0 = 1) (h : X^(d+1) ∣ a*f-z) (k : X^(d+1) ∣ a*g-z) :
    X^(d+1) ∣ f-g := by
  have hfg := dvd_sub h k
  rw [sub_sub_sub_cancel_right,← mul_sub,X_pow_dvd_iff] at hfg
  rw [X_pow_dvd_iff]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have he := hfg n hn
    rw [coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp)] at he
    · simpa only [ha,one_mul] using he
    · rintro ⟨i,j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hj : j < n := by
        change i+j = n at hij
        by_contra hle
        exact hne (Prod.ext (by change i = 0;omega) (by change j = n;omega))
      change a.coeff i * (f-g).coeff j = 0
      rw [ih j hj (hj.trans hn),mul_zero]

end UnitaryQFT.Decoder
