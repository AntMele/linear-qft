import LinearQFT.Expanders.Counting

/-! Count local tables whose neighbors all lie in a prescribed set of checks. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

namespace Local

abbrev Table (X : Type) (B : ℕ) := X × Fin 32 → Fin B
abbrev Check (B : ℕ) := Fin 32 × Fin B

variable {X : Type} [Fintype X] [DecidableEq X] {B : ℕ}

def pairs (S : Finset X) := S ×ˢ (univ : Finset (Fin 32))

omit [Fintype X] [DecidableEq X] in
theorem pairs_card (S : Finset X) : (pairs S).card = 32*S.card := by
  simp [pairs,mul_comm]

def checks (g : Table X B) (S : Finset X) : Finset (Check B) :=
  (pairs S).image (fun j => (j.2,g j))

def captured (S : Finset X) (T : Finset (Check B)) :=
  univ.filter (fun g : Table X B => checks g S ⊆ T)

def allowed (S : Finset X) (T : Finset (Check B)) (j : X × Fin 32) : Finset (Fin B) :=
  univ.filter (fun i => j ∈ pairs S → (j.2,i) ∈ T)

theorem product_count (S : Finset X) (T : Finset (Check B)) :
    ((captured S T).card : ℝ) = ∏ j, ((allowed S T j).card:ℝ) := by
  have he (j : X × Fin 32) : ((allowed S T j).card : ℝ) =
      ∑ i, if i ∈ allowed S T j then 1 else 0 := by
    simp [sum_ite_mem]
  simp only [he]
  rw [Fintype.prod_sum (κ := fun _ => Fin B)]
  simp only [prod_boole,mem_univ,true_implies]
  have hl (g : Table X B) : (∀ i, g i ∈ allowed S T i) ↔ checks g S ⊆ T := by
    simp [allowed,checks,image_subset_iff]
  simp only [hl]
  rw [← sum_filter]
  simp [captured]

omit [Fintype X] in
theorem fewer (S : Finset X) (T : Finset (Check B)) (j : X × Fin 32) (hj : j ∈ pairs S) :
    (allowed S T j).card ≤ T.card := by
  apply card_le_card_of_injOn (fun i => (j.2,i))
  · intro i hi
    exact (mem_filter.mp hi).2 hj
  · intro i _ k _ h
    exact congrArg Prod.snd h

theorem trapped (S : Finset X) (T : Finset (Check B)) (hb : 0 < B) :
    ((captured S T).card:ℝ) ≤
      ((T.card:ℝ)/B)^(32*S.card) * Fintype.card (Table X B) := by
  have hu (j : X × Fin 32) :
      ((allowed S T j).card : ℝ) ≤ (if j ∈ pairs S then (T.card:ℝ)/B else 1) * B := by
    split
    · next hj =>
      rw [div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast fewer S T j hj
    · rw [one_mul]
      exact_mod_cast (card_le_univ _).trans (Fintype.card_fin _).le
  rw [product_count]
  refine (prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hu j)).trans_eq ?_
  rw [prod_mul_distrib,prod_ite,prod_const_one,mul_one,prod_const,prod_const]
  simp [Table,pairs_card]

end Local

end LinearQFT.Expanders
