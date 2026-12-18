import LinearQFT.Decoder.Graph

/-!
The binary Sipser–Spielman argument for a measured syndrome. Expansion
provides many checks with exactly one error and hence a strict-majority
flip. A decoder is free to flip any eligible bit.
-/

namespace LinearQFT.Decoder.Graph
open Finset
open scoped symmDiff

variable {m h d : ℕ} {G : Graph m h} {r : ℝ}

theorem count_singles (hr : G.Regular d) (S : Mask m) :
    2 * (G.neighbors S).card ≤ d*S.card + (G.singles S).card := by
  have he (T : Mask h) : T.card = ∑ j, if j ∈ T then (1:ℕ) else 0 := by
    rw [sum_ite_mem]; simp
  rw [← edges hr, he (G.neighbors S), he (G.singles S), mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [mem_neighbors, mem_singles]
  split_ifs <;> omega

theorem many_singles (hr : G.Regular d) (he : G.Expands d r) {S : Mask m}
    (hs : (S.card:ℝ) ≤ r) : 3 * (d*S.card) ≤ 4 * (G.singles S).card := by
  have := he S hs
  have := count_singles hr S
  omega

/-- U is the current set of unsatisfied checks. -/
def votes (G : Graph m h) (U : Mask h) (i : Fin m) :=
  (U ∩ G.col i).card

def eligible (G : Graph m h) (U : Mask h) (i : Fin m) : Prop :=
  (G.col i).card < 2 * G.votes U i

instance (G : Graph m h) (U : Mask h) (i : Fin m) : Decidable (G.eligible U i) :=
  inferInstanceAs (Decidable (_ < (2:ℕ)*G.votes U i))

theorem at_least_singletons (G : Graph m h) (S : Mask m) :
    (G.singles S).card ≤ ∑ i ∈ S, G.votes (G.syndrome S) i := by
  unfold votes
  rw [← incidence]
  have h : (G.singles S).card = ∑ j ∈ G.singles S, (S ∩ G.row j).card := by
    have H := sum_congr (rfl : G.singles S = G.singles S)
      (fun j hj => (mem_singles G S j).mp hj)
    simpa using H.symm
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (G.singles_subset S) fun _ _ _ => Nat.zero_le _

theorem progress (hd : 0 < d) (hr : G.Regular d) (he : G.Expands d r)
    {S : Mask m} (hs : (S.card:ℝ) ≤ r) (hne : S ≠ ∅) :
    ∃ i ∈ S, G.eligible (G.syndrome S) i := by
  by_contra! h
  have hup : 2 * (∑ i ∈ S, G.votes (G.syndrome S) i) ≤ d * S.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ S, d := sum_le_sum fun i hi => by
        have hn := not_lt.mp (h i hi)
        rwa [hr i] at hn
      _ = _ := by simp [mul_comm]
  have hpos := Nat.mul_pos hd (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  have hl := many_singles hr he hs
  have ha := G.at_least_singletons S
  omega

theorem vote_update (G : Graph m h) (U : Mask h) (i : Fin m) :
    (U ∆ G.col i).card + 2 * G.votes U i = U.card + (G.col i).card :=
  xor_size _ _

theorem decreases {U : Mask h} {i : Fin m} (hf : G.eligible U i) :
    (U ∆ G.col i).card < U.card := by
  have := G.vote_update U i
  unfold eligible at hf
  omega

/-- The distance plus the number of unsatisfied checks cannot increase. -/
theorem potential {S : Mask m} {i : Fin m} (hf : G.eligible (G.syndrome S) i) :
    (S ∆ {i}).card + (G.syndrome (S ∆ {i})).card ≤ S.card + (G.syndrome S).card := by
  rw [syndrome_xor, syndrome_singleton]
  have hd := decreases hf
  have ht := xor_size S {i}
  rw [card_singleton] at ht
  omega

end LinearQFT.Decoder.Graph
