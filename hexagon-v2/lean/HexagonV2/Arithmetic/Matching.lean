import HexagonV2.Checks.Distance
import HexagonV2.Physical.Selection

/-!
# Splitting a sparse layer into disjoint matchings

Number the nonzero entries locally at each row and each column.
All entries with the same pair of numbers can be copied at once.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks HexagonV2.Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Matrix J I ℤ} {B C : ℕ}


open scoped Classical

abbrev Color (B : ℕ) := Fin (B+1) × Fin (B+1)

omit [Fintype I] in
theorem numbers (S : Finset I) (h : S.card ≤ B) :
    ∃ c : I → Fin (B+1), ∀ i ∈ S, ∀ j ∈ S, c i = c j → i = j := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α:=↥S) (β:=Fin (B+1)) (by rw [Fintype.card_coe,Fintype.card_fin]; omega)
  refine ⟨fun i => if h : i ∈ S then u ⟨i,h⟩ else 0,?_⟩
  intro i hi j hj he
  simp only [dif_pos hi,dif_pos hj] at he
  exact congrArg Subtype.val (u.injective he)

theorem colors (h : Sparse E B) :
    ∃ c : J → I → Color B,
      (∀ j i k, E j i ≠ 0 → E j k ≠ 0 → c j i = c j k → i = k) ∧
      (∀ i j k, E j i ≠ 0 → E k i ≠ 0 → c j i = c k i → j = k) := by
  choose r hr using fun j => numbers _ (h.rows j)
  choose q hq using fun i => numbers _ (h.columns i)
  refine ⟨fun j i => (r j i,q i j),?_,?_⟩
  · intro j i k hi hk he
    exact hr j i (by simp [hi]) k (by simp [hk]) (Prod.mk.inj he).1
  · intro i j k hj hk he
    exact hq i j (by simp [hj]) k (by simp [hk]) (Prod.mk.inj he).2

def lookup (E : Matrix J I ℤ) (c : J → I → Color B) (t : Color B) (j : J) : Option I :=
  if h : ∃ i, E j i ≠ 0 ∧ c j i = t then some h.choose else none

omit [Fintype J] in
theorem lookup_some {c : J → I → Color B} {t : Color B} {i : I} {j : J}
    (h : lookup E c t j = some i) : E j i ≠ 0 ∧ c j i = t := by
  unfold lookup at h
  split at h
  · rename_i ht
    rw [← Option.some.inj h]
    exact ht.choose_spec
  · contradiction

theorem matching (h : Sparse E B) :
    ∃ r : Color B → J → Option I,
      (∀ t j k i, r t j = some i → r t k = some i → j = k) ∧
      ∀ {s : ℕ} (x : I → Word s) (j : J),
        ∑ t, ((r t j).map x).getD 0 = encode E x j := by
  obtain ⟨c,hr,hc⟩ := colors h
  refine ⟨lookup E c,?_,?_⟩
  · intro t j k i hj hk
    obtain ⟨ej,cj⟩ := lookup_some hj
    obtain ⟨ek,ck⟩ := lookup_some hk
    exact hc i j k ej ek (cj.trans ck.symm)
  intro s x j
  let S := univ.filter (fun i => E j i ≠ 0)
  calc
    _ = ∑ t, ∑ i ∈ S with c j i = t, x i := by
      apply Finset.sum_congr rfl
      intro t _
      unfold lookup
      split
      · rename_i ht
        have hh := ht.choose_spec
        rw [Finset.sum_eq_single_of_mem ht.choose (by simp [S,hh])]
        · rfl
        intro i hi hi'
        simp only [S,mem_filter,mem_univ,true_and] at hi
        exact (hi' (hr _ _ _ hi.1 hh.1 (hi.2.trans hh.2.symm))).elim
      · rename_i ht
        have he : S.filter (fun i => c j i = t) = ∅ := by
          ext i
          simp [S,show ¬(E j i ≠ 0 ∧ c j i = t) from fun e => ht ⟨i,e⟩]
        simp [he]
    _ = ∑ i ∈ S, x i := Finset.sum_fiberwise S (c j) x
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases h.binary j i with e|e <;> simp [e]
end HexagonV2.Arithmetic
