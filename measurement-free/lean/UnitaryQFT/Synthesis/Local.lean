import UnitaryQFT.Synthesis.PackBatch
import UnitaryQFT.Synthesis.Linear

/-! Linear accounting for a signed batch. The circuit computing the
choice of a summand is charged separately from the local phase gates. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {s n d t l m : ℕ}

theorem compile_batch {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) (ho : Fintype.card O ≤ n)
    (hk : Fintype.card K ≤ n) (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hg : Batch.Both (encoder G H) n) (he : Batch.Both E n) (hc : Batch.Both C n) (hp : Batch.Both P n)
    (rows : Finset J → Finset J) {f : Pair s → ℂ}
    (hm' : m ≤ l)
    (hdec : ∀ b : ℕ, Decoded m l l (LocalWork I J K s (Word b))
      (sample G H C P E f) (fun x => batch t G H (randomMap C P) E rows f x x))
    (hlocal : Compiles (diagonal f) (d*s)) :
    Compiles (batch t G H (randomMap C P) E rows f)
      ((100020+3*d)*n*s + 5*l) := by
  obtain ⟨b,hb,U,hU,hu⟩ := parallel_local (I:=I) (J:=J) (K:=K) hlocal
  have hu' (y) : zeroBlock (init (Outputs I J K s) (zeros (Word b))) U y y =
      localProduct f y := by rw [zeros_word,hu,diagonal_apply_eq]
  obtain ⟨W,hw,hw'⟩ := batch_from_samples hg he hc hp rows (hdec b) hU hu'
  have har := arithmetic_mono hi hj ho hk hs hn
  obtain ⟨hm,hc'⟩ := storage_cost (b:=b) hi hj ho hk hs hn
  have ht : (Fintype.card I + Fintype.card J + Fintype.card K)*(d*s) ≤ 3*d*n*s := by
    refine le_trans (Nat.mul_le_mul_right _ (by omega : _ ≤ 3*n)) ?_
    exact le_of_eq (by ring)
  refine pack_entrance hw hw' ?_ ?_ ?_
  all_goals
    simp only [Nat.add_mul,Nat.mul_assoc] at *
    omega

end UnitaryQFT.Encoding
