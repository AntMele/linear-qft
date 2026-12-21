import UnitaryQFT.Encoding.Expand
import UnitaryQFT.Synthesis.Block

/-! Payload and sign of each sparse key. All levels share the same source
of random bits for the skew matrix and both word vectors. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {J O K : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] {a s t : ℕ}

abbrev RawShift (J O K : Type) (s : ℕ) := (O → Bool) × V J s × V K s
abbrev Change (J O : Type) := Finset J → Finset J → (O → Bool) → O → Bool

def rawBits (J O K : Type) [Fintype J] [Fintype O] [Fintype K] (s : ℕ) :=
  Fintype.card O + s * Fintype.card J + s * Fintype.card K

theorem raw_count (J O K : Type) [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq J] [DecidableEq O] [DecidableEq K] (s : ℕ) :
    Fintype.card (RawShift J O K s) = 2^rawBits J O K s := by
  simp only [RawShift,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,card_word,
    rawBits,pow_add,pow_mul,mul_assoc]

theorem rawShift_wires (J O K : Type) [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq J] [DecidableEq O] [DecidableEq K] (s : ℕ) :
    ∃ e : Word (rawBits J O K s) ≃ RawShift J O K s, Wiring e := by
  have hw : width (RawShift J O K s) = rawBits J O K s := by
    simp [RawShift, V, rawBits]; ring
  rw [← hw]
  obtain ⟨e,he,_⟩ := word_wiring (RawShift J O K s)
  exact ⟨e,he⟩

def splitRawShift (J O K : Type) [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq J] [DecidableEq O] [DecidableEq K] (s : ℕ) :
    Word (rawBits J O K s) ≃ RawShift J O K s :=
  Classical.choose (rawShift_wires J O K s)

theorem splitRawShift_wiring (J O K : Type) [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq J] [DecidableEq O] [DecidableEq K] (s : ℕ) :
    Wiring (splitRawShift J O K s) :=
  Classical.choose_spec (rawShift_wires J O K s)

def pick (E : Matrix K J ℤ) (change : Change J O) (j : ℕ)
    (S T : Finset J) (U I : Finset K) (z : RawShift J O K s) : Bool × Payload J O K s :=
  if hj : j < s then
    let u := leading hj z.2.2
    let b := Classical.choose (sign_unit (plane_dvd (j := j) E S) U I u)
    (b, (z.2.1, change S T z.1), align s (forceZero I u))
  else (false, (z.2.1,z.1), 0)

def payload (E : Matrix K J ℤ) (change : Change J O) (s : ℕ)
    (x : Option (Term a J J K)) (w : Word (rawBits J O K s)) : Bool × Payload J O K s :=
  let z := splitRawShift J O K s w
  match x with
  | none => (false,(z.2.1,z.1),0)
  | some b => pick E change b.1.val b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 z

def evalSign {Y : Type} (F : Y → ℂ) (z : Bool × Y) := sign z.1 * F z.2

def projValue (E : Matrix K J ℤ) (t : ℕ) (F : Payload J O K s → ℂ)
    (j : ℕ) (S : Finset J) (w : O → Bool) (r : V J s) :=
  test (j+1) t (E *ᵥ plane j S) (fun u => F ((r,w),align s u))

omit [DecidableEq O] [Fintype O] in
theorem pick_projection (E : Matrix K J ℤ) (change : Change J O)
    (t : ℕ) (F : Payload J O K s → ℂ) {j : ℕ} (hj : j < s) (S T : Finset J)
    (w : O → Bool) (r : V J s) :
    (∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset, ∑ z : V K s,
      evalSign F (pick E change j S T U I (w,r,z))) =
      -(projValue E t F j S (change S T w) r) * volume s K := by
  let G := fun u : V K (j+1) => F ((r,change S T w),align s u)
  have he (U I : Finset K) (z : V K s) :
      evalSign F (pick E change j S T U I (w,r,z)) =
        signedTerm (E *ᵥ plane j S) U I (leading hj z) * G (forceZero I (leading hj z)) := by
    simp only [evalSign,pick,dif_pos hj,G]
    rw [← Classical.choose_spec (sign_unit (plane_dvd E S) U I (leading hj z))]
  have hv := fixed_word_subtraction hj t (E *ᵥ plane j S) G
  simp only [← sum_div] at hv
  simp_rw [he]
  exact ((eq_div_iff (by simp [volume])).mp hv).symm

omit [DecidableEq K] in
theorem swap_subsets {Y : Type} [Fintype Y] (t : ℕ) (F : Finset K → Finset K → Y → ℂ) :
    (∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset, ∑ y, F U I y) =
      ∑ y, ∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset, F U I y := by
  simp_rw [sum_comm (t := (univ : Finset Y)) (s := Finset.powerset _)]
  rw [sum_comm]

theorem pick_sum (E : Matrix K J ℤ) (change : Change J O)
    (t : ℕ) (F : Payload J O K s → ℂ) {j : ℕ} (hj : j < s) (S T : Finset J) :
    (∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset, ∑ z : RawShift J O K s,
      evalSign F (pick E change j S T U I z)) =
      ∑ w, ∑ r, -(projValue E t F j S (change S T w) r) * volume s K := by
  simp only [Fintype.sum_prod_type]
  rw [swap_subsets]
  apply sum_congr rfl
  intro w _
  rw [swap_subsets]
  exact sum_congr rfl fun r _ => pick_projection E change t F hj S T w r

end UnitaryQFT.Encoding.Sparse
