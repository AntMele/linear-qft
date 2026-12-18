import LinearQFT.Classical.Time

/-!
When enumerating sources in increasing order, every destination receives
a nondecreasing list. Only a comparison with the last element is needed
to suppress duplicates. In particular there is no sort of m elements.
-/

namespace LinearQFT.DecodeRAM
open Decoder Finset

variable {m : ℕ} {u : Mask m} {i : Fin m} {x : ℕ → ℕ}

theorem append_largest (hh : ∀ j ∈ u, j ≤ i) (hi : i ∉ u) :
    (insert i u).sort (· ≤ ·) = u.sort (· ≤ ·) ++ [i] := by
  have hn : (u.sort (· ≤ ·) ++ [i]).Nodup := by
    refine List.nodup_append.mpr ⟨sort_nodup _ _, by simp, ?_⟩
    simp only [mem_sort,List.mem_singleton]
    rintro a ha _ rfl rfl
    exact hi ha
  apply List.eq_of_perm_of_sorted _ (sort_sorted _ _)
  · apply List.pairwise_append.mpr
    exact ⟨sort_sorted _ _, List.pairwise_singleton _ _, by simpa using hh⟩
  apply (List.perm_ext_iff_of_nodup (sort_nodup _ _) hn).mpr
  intro a
  simp [or_comm]

theorem stored_append (hx : HasSet x u) (hh : ∀ j ∈ u, j ≤ i) (hi : i ∉ u) :
    HasSet (Function.update x u.card i.val) (insert i u) := by
  rw [hasSet_iff,append_largest hh hi]
  have hl := (hasSet_iff x u).mp hx
  intro j hj
  rw [zero_add]
  by_cases hj' : j < (u.sort (· ≤ ·)).length
  · rw [List.getElem_append_left hj',Function.update_of_ne (show j ≠ u.card by
      rw [length_sort] at hj'; omega)]
    simpa using hl j hj'
  · have he : j = u.card := by
      simp only [List.length_append,length_sort,List.length_singleton] at hj hj'
      omega
    rw [List.getElem_append_right (by omega),List.getElem_singleton,he,Function.update_self]

theorem stored_last (hx : HasSet x u) (hh : ∀ j ∈ u, j ≤ i) (hu : 0 < u.card) :
    x (u.card - 1) = i.val ↔ i ∈ u := by
  have hz : u.card - 1 < u.card := by omega
  have he := hx ⟨u.card - 1,hz⟩
  rw [orderEmbOfFin_last rfl hu] at he
  change x (u.card-1) = _ at he
  rw [he,Fin.val_inj,max'_eq_iff]
  tauto

end LinearQFT.DecodeRAM
