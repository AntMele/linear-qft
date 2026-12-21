import UnitaryQFT.Encoding.ExpandSum
import UnitaryQFT.Encoding.PivotSample

/-! The exact signed average is the diagonal of Batch.batch. The
pivots for the three-group matrix are supplied by the encoding proof. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {a s t : ℕ}
    {C P : Matrix O J ℤ} {rows : Finset J → Finset J} {change : Change J O}

theorem signed_value (hp : PivotMean C P rows change) (E : Matrix K J ℤ) (t : ℕ)
    (F : Payload J O K s → ℂ) (hs : s ≤ 2^a) :
    let V := fun b : Option (Term a J J K) =>
      (∑ z, evalSign F (payload E change s b z)) / (2:ℂ)^rawBits J O K s
    V none + (∑ b ∈ terms a s t rows K, V (some b) / 2^(rows b.2.1).card) =
      rawSum C P rows E t F / ((2:ℂ)^s)^Fintype.card J / Fintype.card (O → Bool) := by
  let d := (2:ℂ)^rawBits J O K s
  let W := fun b : Option (Term a J J K) => ∑ z, evalSign F (payload E change s b z)
  have he (x : ℂ) (c : ℕ) : x / d / 2^c = x / 2^c / d := by ring
  change W none / d + (∑ b ∈ terms a s t rows K, W (some b) / d / 2^(rows b.2.1).card) = _
  have hu : W none + (∑ b ∈ terms a s t rows K, W (some b) / 2^(rows b.2.1).card) =
      rawSum C P rows E t F * volume s K := payload_sum hp E t F hs
  simp_rw [he,← sum_div,← add_div]
  rw [hu]
  simp only [d,rawBits,pow_add,pow_mul,Fintype.card_fun,Fintype.card_bool,volume,Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

omit [DecidableEq I] in
theorem signed_batch_eq (hp : PivotMean C P rows change) (G H : Matrix J I ℤ)
    (E : Matrix K J ℤ) (t : ℕ) (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1)
    (hs : s ≤ 2^a) (x : Input I s) :
    signedMean s t rows (payload (a := a) E change s) (sample G H C P E f) x =
      batch t G H (randomMap C P) E rows f x x := by
  let F := fun z => sample G H C P E f z x
  rw [batch,diagonal_apply_eq]
  refine congrArg ((3/4:ℂ) * ·) ((signed_value hp E t F hs).trans ?_)
  rw [averaged]
  simp_rw [implemented_outputs G H C P E _ x rows t f hf]
  rw [← sum_div]
  rfl

theorem pivot_mean_exists
    (ht : ∀ S, Toggle (rows S) (marked C P rows S)) :
    ∃ change, PivotMean C P rows change := by
  choose change h using fun S => pivot_sample (ht S) (fun _ => inter_subset_right)
  exact ⟨change,h⟩

variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

omit [DecidableEq I] in
theorem grouped_batch_eq (A : Matrix O (Group R) ℤ) (G H : Matrix (Groups R) I ℤ)
    (E : Matrix K (Groups R) ℤ) (t : ℕ) (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) :
    let D := allGroups A
    let T := repeatRows (repeatNext (cyclic R O))
    ∃ change, ∀ x : Input I s,
      signedMean s t (occupied A) (payload (a := Nat.clog 2 s) E change s)
        (sample G H D T E f) x =
      batch t G H (randomMap D T) E (occupied A) f x x := by
  obtain ⟨change,hp⟩ := pivot_mean_exists (occupied_toggle A)
  exact ⟨change, signed_batch_eq hp G H E t f hf (Nat.le_pow_clog (by decide : 1 < 2) s)⟩

end UnitaryQFT.Encoding.Sparse
