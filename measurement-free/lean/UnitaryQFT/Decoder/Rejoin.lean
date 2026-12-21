import UnitaryQFT.Decoder.Descend
/-! An isolated record can be returned from its parent to the child
without overwriting an earlier assignment in that child. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff
variable {u t k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

omit [Fintype I] in
theorem fits_restrict {S T : Finset I} {a b : I → Color} (fit : P.Fits u S a)
    (ht : T ⊆ S) (he : ∀ i ∈ T, a i = b i) : P.Fits u T b := by
  intro i hi j hj hh hb
  exact fit i (ht hi) j (ht hj) (by rwa [he i hi,he j hj]) (by rwa [he i hi])

theorem join_store (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {S T : Finset I} {a b : I → Color} (ht : T ⊆ S)
    (fit : P.Fits u S (fun i => if i ∈ T then b i else a i)) :
    joinRecords (record P u (P.store u (S \ T) a),record P u (P.store u T b)) =
    record P u (P.store u S (fun i => if i ∈ T then b i else a i)) := by
  have h₁ : P.Fits u (S \ T) a := fits_restrict fit sdiff_subset
    (fun _ hi => if_neg (mem_sdiff.mp hi).2)
  have h₂ : P.Fits u T b := fits_restrict fit ht (fun _ hi => if_pos hi)
  let x := record P u (P.store u (S \ T) a)
  let y := record P u (P.store u T b)
  refine banks_ext hs ?_ (blank_record _) ?_
  · intro j
    simp only [joinRecords]
    split
    next hv => exact fun hh => (hh hv).elim
    next => exact blank_record _ j
  intro c i
  have h : names (joinRecords (x,y)) c i ↔ names x c i ∨ names y c i := by
    by_cases hv : (x (home P u c i)).1 = true
    · have hnot : ¬ names y c i := by
        intro he
        obtain ⟨j,hj,hj'⟩ := exists_name hs hv
        obtain ⟨hjS,hjT⟩ := (names_store h₁ c j).mp hj'
        obtain ⟨hi,hb⟩ := (names_store h₂ c i).mp he
        obtain ⟨hjS,hni⟩ := mem_sdiff.mp hjS
        have hh : P.groupOf u c j = P.groupOf u c i :=
          sigma_mk_injective (β:=P.Layers u) hj
        have hji : i = j := fit i (ht hi) j hjS (by simp [hi,hni,hjT,hb]) (by
          simp only [if_pos hi,hb]
          rw [← show P.bucket u c j = P.bucket u c i from congrArg Subtype.val hh]
          exact P.mem _ _ _)
        exact hni (hji ▸ hi)
      rw [or_iff_left hnot]
      simp only [names,joinRecords,if_pos hv]
    · have hh : ¬ names x c i := fun hi => hv hi.1
      rw [or_iff_right hh]
      simp only [names,joinRecords,if_neg hv]
  rw [h,names_store fit]
  unfold x y
  rw [names_store h₁,names_store h₂,mem_sdiff]
  by_cases hi : i ∈ T
  · simp [hi,ht hi]
  · simp [hi]

end UnitaryQFT.Voting.Grid
