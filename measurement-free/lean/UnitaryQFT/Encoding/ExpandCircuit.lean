import UnitaryQFT.Encoding.ExpandBatch
import UnitaryQFT.Encoding.SelectorTerms

/-! The value of the physical selector and the projection of the
circuit using the full sparse sampler, including its extra seed bits.
The route and flag gates can either be supplied separately or built
using the finite table bound. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {I J O K B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    [Reg B] [Fintype B] [DecidableEq B] {s t a n k m l r b g p : ℕ}
    {C P : Matrix O J ℤ} {rows : Finset J → Finset J} {change : Change J O}

omit [DecidableEq I] in
theorem selector_batch (hp : PivotMean C P rows change) (G H : Matrix J I ℤ)
    (E : Matrix K J ℤ) (e : Cell J J K ↪ Fin n × Fin k)
    (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) (hs : s ≤ 2^a)
    (hw : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (x : Input I s) :
    let V := fun b : Option (Term a J J K) =>
      (∑ z, evalSign (fun q => sample G H C P E f q x) (payload E change s b z)) /
        (2:ℂ)^rawBits J O K s
    (∑ u : Raw a n k m, value V (assignedTerm e (selector e s t rows u))) =
      (2:ℂ)^budget a n k m * batch t G H (randomMap C P) E rows f x x := by
  intro V
  rw [selector_mean e s rows V hw, ← signed_batch_eq hp G H E t f hf hs]
  rfl

def sparseBits (J O K : Type) [Fintype J] [Fintype O] [Fintype K] (s k m : ℕ) :=
  budget (Nat.clog 2 s) (ceilGroups (length J J K) k) k m + rawBits J O K s

def sparseInit (I J O K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] (s k m : ℕ) (B : Type)
    [Reg B] [Fintype B] [DecidableEq B] :=
  entrance (Input I s) (Payload J O K s) (zeros (LocalWork I J K s B)) (sparseBits J O K s k m)

theorem sparse_circuit (hp : PivotMean C P rows change)
    {G H : Matrix J I ℤ} {E : Matrix K J ℤ} (hg : Both (encoder G H) b) (he : Both E b)
    (hc : Both C g) (ht : Both P p) (hk : 0 < k)
    (hw : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      Nat.clog 2 s+ceilGroups (length J J K) k+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1)
    {U : Sq (Outputs I J K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y) :
    let d := randomCost s b g p (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    let w := sparseBits J O K s k m
    let choice := selectTerm (layout J J K hk) s t m rows
      (payload (a := Nat.clog 2 s) E change s)
    let A := Input I s
    let Y := Payload J O K s
    let D := LocalWork I J K s B
    Gates 3 (multiplex (fun i => perm (route (X := A) (B := D) (choice i)))) l r →
    Gates 3 (multiplex (fun i => onRight ((A × Y) × D) (flag (choice i)))) l r →
    ∃ W, Gates 3 W (3*l+2*w+(d+u+d)) (max r (max d v)) ∧
      zeroBlock (sparseInit I J O K s k m B) W = batch t G H (randomMap C P) E rows f := by
  intro d w choice A Y D ha hb
  have hw' := readback_cost (random_gates hg he hc ht s s) hU
  have hk' := (reorder_wires (X := Input I s) (Y := V J s) (R := O → Bool)
    (T := V K s)).prod (Wiring.refl (LocalWork I J K s B))
  have hv := hw'.view hk'
  let e := reorder (Input I s) (V J s) (O → Bool) (V K s)
  let re := e.prodCongr (Equiv.refl (LocalWork I J K s B))
  let V' := readback (selected (s := s) (k := s) G H C P E) U
  have hz : zeroBlock (init (Input I s × Payload J O K s) (zeros (LocalWork I J K s B)))
      (V'.submatrix re re) = diagonal (fun x => sample G H C P E f x.2 x.1) := by
    unfold re
    rw [reindex_block, zeros_prod, readback_block]
    ext x y
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,hu]
    simp only [e.injective.eq_iff]
    rfl
  have hd := decoded_terms hk s rows (payload E change s) (sample G H C P E f) hw ha hb
  obtain ⟨W,hw'',hW⟩ := decoded_realize hz hv hd
  refine ⟨W,hw'',?_⟩
  refine hW.trans ?_
  ext x y
  rw [diagonal_apply,signed_batch_eq hp G H E t f hf (Nat.le_pow_clog (by decide : 1 < 2) s)]
  simp [batch,diagonal_apply]

end UnitaryQFT.Encoding.Sparse
