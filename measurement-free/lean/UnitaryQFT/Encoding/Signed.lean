import UnitaryQFT.Encoding.Coherent

/-! A circuit whose zero block is exactly Batch.batch. The selector is
implemented here by a general finite lookup tree. Its cost is exponential
in the number of selector bits. No efficient lookup claim is made. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {X Y R T B : Type} [Reg X] [Reg Y] [Reg R] [Reg T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B] {s t g a b m : ℕ}

def reorder (X Y R T : Type) : (X × (Y × R) × T) ≃ (((X × Y) × R) × T) :=
  (Equiv.prodAssoc X (Y × R) T).symm.trans
    ((Equiv.prodAssoc X Y R).symm.prodCongr (Equiv.refl T))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem reorder_wires : Wiring (reorder X Y R T) :=
  (Wiring.assoc _ _ _).symm.trans ((Wiring.assoc _ _ _).symm.prod (Wiring.refl _))

omit [Reg X] [Reg Y] [Reg B] in
theorem reindex_block (e : Y ≃ X) (U : Sq (X × B)) (z : B) :
    let k := e.prodCongr (Equiv.refl B)
    zeroBlock (init Y z) (U.submatrix k k) =
      (zeroBlock (init X z) U).submatrix e e := by
  ext x y
  rw [Taylor.init_entry,Matrix.submatrix_apply,Matrix.submatrix_apply,Taylor.init_entry]
  rfl

theorem entrance_clean (m : ℕ) (X Y B : Type)
    [Fintype X] [Fintype Y] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    [Reg Y] [Reg B] :
    entrance X Y (zeros B) m = move (fun x => ((((x,zeros Y),zeros B),false),(0:Word m))) := by
  have he : init (Staged X Y B) (0 : Word m) =
      move (fun z : Staged X Y B => (z,0)) := by
    simpa [init,zeroIn] using (zero_move (A := Staged X Y B) (B := Word m))
  rw [entrance,he,start,move_mul]

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]

abbrev LocalWork (I J K : Type) (s : ℕ) (B : Type) := Outputs I J K s × B

def batchInit (I J O K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] (s : ℕ) (B : Type)
    [Reg B] [Fintype B] [DecidableEq B] :=
  entrance (Input I s) (Payload J O K s) (zeros (LocalWork I J K s B)) (selectorBits s J O K)

/-- The only supplied quantum circuit is the product layer U.
The arithmetic and the normalized sum are implemented by the proof. -/
theorem signed_batch {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) b) (he : Both E b) (hc : Both C g) (hp : Both P a)
    (rows : Finset J → Finset J) (hr : Rare s t K C P rows)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1)
    {U : Sq (Outputs I J K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y) :
    let d := randomCost s b g a (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    let m := selectorBits s J O K
    let l := selectorCost m (width (Payload J O K s)) + (d+u+d)
    ∃ W, Alphabet W (9*l) (max m (max d v)) ∧
      zeroBlock (batchInit I J O K s B) W = batch t G H (randomMap C P) E rows f := by
  have hw := readback_cost (random_gates hg he hc hp s s) hU
  have hk := (reorder_wires (X := Input I s) (Y := V J s) (R := O → Bool)
    (T := V K s)).prod (Wiring.refl (LocalWork I J K s B))
  have hv := hw.view hk
  let e := reorder (Input I s) (V J s) (O → Bool) (V K s)
  let r := e.prodCongr (Equiv.refl (LocalWork I J K s B))
  let D := readback (selected (s := s) (k := s) G H C P E) U
  have hz : zeroBlock (init (Input I s × Payload J O K s) (zeros (LocalWork I J K s B)))
      (D.submatrix r r) = diagonal (fun x => sample G H C P E f x.2 x.1) := by
    unfold r
    rw [reindex_block, zeros_prod, readback_block]
    ext x y
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,hu]
    simp only [e.injective.eq_iff]
    rfl
  obtain ⟨W,hw',hW⟩ := realize hz hv (batch_tickets G H C P E f hf rows hr)
  refine ⟨W,Alphabet.of_gates hw',?_⟩
  rw [batchInit,hW]
  ext x y
  simp [batch]

end UnitaryQFT.Encoding
