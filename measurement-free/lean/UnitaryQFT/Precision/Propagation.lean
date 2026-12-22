import UnitaryQFT.Precision.Marks
import UnitaryQFT.Precision.Hadamard

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Each propagation step either preserves the exponent or spends
one unit of the bound in Marks. Both evaluations use the same path. -/

variable {n : ℕ} {l : List (Gate n)} {x f : Bits n} {z : Bits n → Bool}
  {d S : Finset (Fin n)} {i : Fin n}

structure Valid (f : Bits n) (d S : Finset (Fin n)) : Prop where
  active : ∀ i ∈ d, f i = true
  seen : ∀ i, f i = true → i ∈ S

theorem Valid.next {f' : Bits n} (h : Valid f d S) (hi : i ∉ d)
    (he : ∀ j, j ≠ i → f' j = f j) : Valid f' d (insert i S) := by
  constructor
  · intro j hj
    rw [he j (by rintro rfl; contradiction)]; exact h.active _ hj
  · intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    · rw [he _ hji] at hj; exact mem_insert_of_mem (h.seen j hj)

theorem Valid.erase (h : Valid f d S) (i : Fin n) : Valid f (d.erase i) S :=
  ⟨fun j hj => h.active j (mem_of_mem_erase hj),h.seen⟩

abbrev Scored (k : ℕ) (l : List (Gate n)) (x f : Bits n)
    (z : Bits n → Bool) (d : Finset (Fin n)) :=
  Scaled k (score false (state false l x) f z d) (score true (state true l x) f z d)

def Propagates (l : List (Gate n)) (x : Bits n) : Prop :=
  ∀ (f : Bits n) z d S, Good z → Valid f d S → Scored (budget l d S) l x f z d

theorem base (x : Bits n) : Propagates [] x := by
  intro f z d S _ hv
  have he (s : Bool) : score s (state s [] x) f z d =
      (if mix f x = x then sg (z x) * pending s d x else 0) := by
    change score s (basis x) f z d = _
    rw [score,Finset.sum_eq_single x]
    · simp [basis,Pi.single_apply,ite_mul]
    · intro y _ h; simp [basis,Pi.single_apply,h]
    · simp
  unfold Scored
  rw [he,he]
  by_cases hh : mix f x = x
  · have hd : d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hei := congrFun hh i
      simp [hv.active i hi] at hei
    simp only [if_pos hh,hd,pending,prod_empty,mul_one]
    cases z x
    · simpa only [sg_false,Int.cast_one] using (Scaled.int 1).mono (Nat.zero_le (budget [] ∅ S))
    · simpa only [sg_true,Int.cast_neg,Int.cast_one] using
        (Scaled.int (-1)).mono (Nat.zero_le (budget [] ∅ S))
  · simpa only [if_neg hh,Int.cast_zero] using
      (Scaled.int 0).mono (Nat.zero_le (budget [] d S))

theorem through_T (ih : Propagates l x) (i : Fin n) : Propagates (l ++ [.T i]) x := by
  intro f z d S hz hv
  unfold Scored
  rw [state_snoc,state_snoc]
  cases hf : f i with
  | false =>
    rw [score_off _ _ _ _ hf,score_off _ _ _ _ hf]
    exact (ih f z d S hz hv).mono (budget_T l i _ _ _ (by omega))
  | true =>
    by_cases hd : i ∈ d
    · have hni := notMem_erase i d
      have ht (s : Bool) : score s (evolve s (state s l x) (.T i)) f z d =
          -(Complex.I*score s (state s l x) f (markZ z i) (d.erase i)) := by
        simpa only [insert_erase hd] using score_pair s (state s l x) f z hf hni
      rw [ht,ht]
      exact (ih f _ _ S (hz.mark i) (hv.erase i)).imag.neg.mono
        (budget_T l i _ _ _ ((card_le_card (erase_subset i d)).trans (Nat.le_succ _)))
    · rw [score_start _ _ _ _ hf hd,score_start _ _ _ _ hf hd]
      have hv' : Valid f (insert i d) S := by
        refine ⟨?_,hv.seen⟩
        intro j hj; rcases mem_insert.mp hj with rfl | hj
        · exact hf
        · exact hv.active _ hj
      exact (ih f _ _ S hz hv').mono (budget_T l i _ _ _ (card_insert_le i d))

/-- If the marked wire has no pending T, a Clifford changes only the
masks and possibly the sign of the expectation. -/
theorem through_clear {g : Gate n} (hg : tag g = some i) (ih : Propagates l x)
    (hz : Good z) (hv : Valid f d S) (hi : i ∉ d) :
    Scored (budget l d (insert i S)) (l ++ [g]) x f z d := by
  unfold Scored; rw [state_snoc,state_snoc]
  cases g with
  | T => contradiction
  | H j =>
    have e : j = i := Option.some.inj hg
    subst j
    obtain ⟨b,hb⟩ := hz (pin i)
    rw [score_hadamard hi _ _ _ _ b hb,score_hadamard hi _ _ _ _ b hb]
    have hs := ih (shiftMask i b f) _ d (insert i S) (hz.shift i b f) (hv.next hi
      (by intro j hj; unfold shiftMask; split <;> simp [hj]))
    cases (f i && b)
    · simpa only [sg_false,one_mul] using hs
    · simpa only [sg_true,neg_one_mul] using hs.neg
  | CNOT j k h =>
    have e : k = i := Option.some.inj hg
    subst k
    rw [score_cnot _ _ _ _ h hi,score_cnot _ _ _ _ h hi]
    exact ih _ _ _ (insert i S) (hz.comp j i) (hv.next hi
      (by intro r hr; exact Function.update_of_ne hr _ _))

theorem through_mark {g : Gate n} (hg : tag g = some i) (ih : Propagates l x) :
    Propagates (l ++ [g]) x := by
  intro f z d S hz hv
  by_cases hi : i ∈ d
  · have he := notMem_erase i d
    have hu := through_clear hg ih hz (hv.erase i) he
    have hw := through_clear hg ih (hz.mark i) (hv.erase i) he
    have hc := (hu.sub hw.imag).divide.mono (budget_spend hg l he (hv.seen i (hv.active i hi)))
    rw [insert_erase hi] at hc
    have eq (s : Bool) := expand_pending s (state s (l ++ [g]) x) f z he
    simp only [insert_erase hi] at eq
    unfold Scored
    rw [eq,eq]
    exact hc
  · exact (through_clear hg ih hz hv hi).mono (budget_mark hg l d S)

theorem propagate (l : List (Gate n)) (x : Bits n) : Propagates l x := by
  induction l using List.reverseRecOn with
  | nil => exact base _
  | append_singleton l g ih =>
    cases g with
    | T i => exact through_T ih i
    | H i => exact through_mark (i:=i) rfl ih
    | CNOT i j h => exact through_mark (i:=j) rfl ih

end UnitaryQFT.Precision
