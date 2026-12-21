import UnitaryQFT.Encoding.Counting

/-! Applying the product-phase error bound to a physical circuit. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {I R O K B : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] [Reg B] [Fintype B] [DecidableEq B]

/-- The selected upper block has the claimed normalization and error.
The explicit gate bound includes the finite lookup cost for the selector. -/
theorem signed_error {α : ℝ} {c g a s b : ℕ} {G H : Matrix (Groups R) I ℤ}
    {E : Matrix K (Groups R) ℤ} (h : Codes α c G H E)
    {C P : Matrix O (Groups R) ℤ} (hc : Both C g) (hp : Both P a)
    (rows : Finset (Groups R) → Finset (Groups R))
    (hr : ∀ S, ∀ i ∈ rows S, i.2.1 = true)
    (hb : 0 < b) (hsize : (c:ℝ) ≤ b * α) (hs : s ≤ b)
    (f : Pair s → ℂ) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : ∀ x, ‖f x - 1‖ ≤ 1 / (2:ℝ)^(16*b))
    {U : Sq (Outputs I (Groups R) K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I (Groups R) K s) (zeros B)) U y y =
        localProduct (localGate f) y) :
    let t := cutoff α (Fintype.card I)
    let d := randomCost s (c * Fintype.card I) g a (Fintype.card I)
      (Fintype.card (Groups R)) (Fintype.card O) (Fintype.card K)
    let m := selectorBits s (Groups R) O K
    let l := selectorCost m (width (Payload (Groups R) O K s)) + (d+u+d)
    Rare s t K C P rows →
    ∃ W, Alphabet W (9*l) (max m (max d v)) ∧
      ‖zeroBlock (batchInit I (Groups R) O K s B) W -
        ((3/4:ℂ) * coefficient f 0 ^ Fintype.card (I ⊕ Groups R)) •
          diagonal (ideal : Input I s → ℂ)‖ ≤ 1 / 2^(b*(t+1)) := by
  intro t d m l hrare
  have hz : ∀ y, localGate f (0,y) = 1 := by simp [localGate,hzero]
  obtain ⟨W,hw,he⟩ := signed_batch h.group_cost h.extra_cost hc hp rows hrare hz hU hu
  refine ⟨W,hw,?_⟩
  rw [he]
  exact h.error (randomMap C P) rows hr hb hsize hs f hzero hf hδ

end UnitaryQFT.Encoding
