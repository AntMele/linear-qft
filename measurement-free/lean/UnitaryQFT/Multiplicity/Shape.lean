import UnitaryQFT.Order.Sort

/-! Counting reciprocal factors in Appendix K. An entry at position j counts groups with more than j factors, starting at j = 0. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}


def height (x : Fin g → ℕ) (j : ℕ) : ℕ := #{i | j < x i}

theorem height_le (x : Fin g → ℕ) (j : ℕ) : height x j ≤ g := by
  simpa only [card_fin] using card_le_card (filter_subset (fun i => j < x i) univ)

theorem height_anti (x : Fin g → ℕ) : Antitone (height x) := by
  intro u v huv
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt huv (mem_filter.mp hi).2⟩)

theorem height_perm {x y : Fin g → ℕ} (h : Order.Permutes x y) : height y = height x := by
  obtain ⟨e,he⟩ := h
  funext j
  have hh := Equiv.sum_comp e (fun i => if j < x i then 1 else (0 : ℕ))
  simp only [height, he]
  simpa only [sum_boole, Nat.cast_id] using hh

theorem entry_le (x : Fin g → ℕ) (i : Fin g) : x i ≤ ∑ j, x j :=
  single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem below (h : i ≤ K) : #{j : Fin K | j.val < i} = i := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · rw [show (univ.filter fun j : Fin K => j.val < i) = Iio (⟨i,h⟩ : Fin K) by
      ext j; simp only [mem_filter,mem_univ,true_and,mem_Iio];rfl,Fin.card_Iio]

theorem total {x : Fin g → ℕ} (h : ∑ i, x i ≤ K) :
    ∑ j : Fin K, height x j.val = ∑ i, x i := by
  calc
    _ = ∑ j : Fin K, ∑ i, if j.val < x i then 1 else 0 := by simp [height, sum_boole]
    _ = ∑ i, ∑ j : Fin K, if j.val < x i then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun i _ => by
      rw [sum_boole, Nat.cast_id, below ((entry_le x i).trans h)]

/-- It suffices to check a single entry for each positive count. -/
def corners (x : Fin g → ℕ) (y : Fin K → ℕ) : Prop :=
  ∀ i (h : 0 < x i) (h' : x i ≤ K), i.val < y ⟨x i-1, by omega⟩

theorem unique {x : Fin g → ℕ} {y : Fin K → ℕ}
    (hx : Antitone x) (h : ∑ i, x i ≤ K) :
    (Antitone y ∧ ∑ j, y j = ∑ i, x i ∧ corners x y) ↔
      ∀ j, y j = height x j.val := by
  constructor
  · rintro ⟨hy,hs,hc⟩
    have le (j : Fin K) : height x j.val ≤ y j := by
      by_cases hg : y j ≤ g
      · apply le_trans _ (below hg).le
        apply card_le_card
        intro i hi
        have he : j.val < x i := (mem_filter.mp hi).2
        have hk := (entry_le x i).trans h
        have hv : 0 < x i := by omega
        exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (hc i hv hk)
          (hy (show j ≤ (⟨x i-1, by omega⟩ : Fin K) from Nat.le_sub_one_of_lt he))⟩
      · exact le_trans (height_le _ _) (by omega)
    have eq := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => le j)).mp ((total h).trans hs.symm)
    exact fun j => (eq j (mem_univ j)).symm
  · intro he
    refine ⟨fun i j hij => by rw [he,he]; exact height_anti x hij, ?_, ?_⟩
    · simp only [he, total h]
    · intro i hp hk
      rw [he]
      apply Nat.succ_le_iff.mp
      rw [Nat.succ_eq_add_one, ←Fin.card_Iic i]
      apply card_le_card
      exact fun j hj => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le
        (Nat.sub_lt hp (by decide : 0 < 1)) (hx (mem_Iic.mp hj))⟩

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
