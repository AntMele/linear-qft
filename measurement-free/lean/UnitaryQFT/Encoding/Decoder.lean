import UnitaryQFT.Encoding.Toggle

/-! A sharper gate estimate whenever the ticket selectors admit
more efficient implementations. We still call the local circuit only once. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Shifts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B] {m g a l r : ℕ}

/-- A signed list of samples indexed by m fair bits, together with
gate bounds for loading the samples and implementing their signs. -/
def Decoded (m l r : ℕ) (B : Type) [Reg B] [Fintype B] [DecidableEq B]
    (F : Y → X → ℂ) (f : X → ℂ) : Prop :=
  ∃ p : Word m → Option (Bool × Y),
    (∀ x, ∑ i, lookup F (p i) x = (2:ℂ)^m * f x) ∧
    Gates 3 (multiplex (fun i => perm (route (X := X) (B := B) (p i)))) l r ∧
    Gates 3 (multiplex (fun i => onRight ((X × Y) × B) (flag (p i)))) l r

def listCost (m w : ℕ) := max (tableCost w m) (tableCost 3 m)

theorem decoded_table {F : Y → X → ℂ} {f : X → ℂ}
    (h : Tickets F (2^m) (fun x => (2:ℂ)^m * f x)) :
    Decoded m (listCost m (width Y)) m B F f := by
  obtain ⟨p,hp⟩ := h.pack (A := Word m) (card_word m).ge
  have ha := word_table (fun i => route_gates (X := X) (B := B) (p i))
  have hb := word_table (fun i => (flag_gates (p i)).right ((X × Y) × B))
  exact ⟨p,hp,ha.mono (le_max_left _ _) (by omega),hb.mono (le_max_right _ _) (by omega)⟩

theorem decoded_realize {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B} {f : X → ℂ}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun y => F y.2 y.1))
    (hg : Gates 3 U g a) (h : Decoded m l r B F f) :
    ∃ W, Gates 3 W (3*l+2*m+g) (max r a) ∧
      zeroBlock (entrance X Y z m) W = diagonal f := by
  obtain ⟨p,hp,ha,hb⟩ := h
  have hx : Gates 3 (multiplex (fun i => slot U (p i))) (3*l+g) (max r a) := by
    simp only [slot,mux_mul,mux_const]
    exact ((ha.mul (hb.mul ((hg.left Bool).left (Word m)))).mul ha).mono (by omega) (by omega)
  have hc := (wordHadamards_gates m).right (Staged X Y B)
  have hd : Gates 3 (signedCircuit U p) (3*l+2*m+g) (max r a) :=
    ((hc.adjoint.mul hx).mul hc).mono (by omega) (by omega)
  refine ⟨_,hd,?_⟩
  rw [signed_block hu]
  ext x y
  by_cases he : x = y
  · subst y
    simp only [Matrix.sum_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,← mul_sum,hp]
    field_simp
  · simp [Matrix.sum_apply,he]

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {s t b : ℕ}

def BatchDecoder (s t l r : ℕ) (B : Type) [Reg B] [Fintype B] [DecidableEq B]
    (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (f : Pair s → ℂ) : Prop :=
  Decoded (selectorBits s J O K) l r (LocalWork I J K s B)
    (sample G H C P E f) (fun x => batch t G H (randomMap C P) E rows f x x)

theorem batch_decoder_table {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (hr : Rare s t K C P rows)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1) :
    let m := selectorBits s J O K
    BatchDecoder s t (listCost m (width (Payload J O K s))) m B G H C P E rows f :=
  decoded_table (batch_tickets G H C P E f hf rows hr)

theorem batch_from_samples {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) b) (he : Both E b) (hc : Both C g) (hp : Both P a)
    (rows : Finset J → Finset J)
    {f : Pair s → ℂ} (hr : Decoded m l r (LocalWork I J K s B) (sample G H C P E f)
      (fun x => batch t G H (randomMap C P) E rows f x x))
    {U : Sq (Outputs I J K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y) :
    let d := randomCost s b g a (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    let k := (3*l+2*m) + (d+u+d)
    ∃ W, Gates 3 W k (max r (max d v)) ∧
      zeroBlock (entrance (Input I s) (Payload J O K s) (zeros (LocalWork I J K s B)) m) W = batch t G H (randomMap C P) E rows f := by
  have hw := readback_cost (random_gates hg he hc hp s s) hU
  have hk := (reorder_wires (X := Input I s) (Y := V J s) (R := O → Bool)
    (T := V K s)).prod (Wiring.refl (LocalWork I J K s B))
  have hv := hw.view hk
  let e := reorder (Input I s) (V J s) (O → Bool) (V K s)
  let re := e.prodCongr (Equiv.refl (LocalWork I J K s B))
  let D := readback (selected (s := s) (k := s) G H C P E) U
  have hz : zeroBlock (init (Input I s × Payload J O K s) (zeros (LocalWork I J K s B)))
      (D.submatrix re re) = diagonal (fun x => sample G H C P E f x.2 x.1) := by
    unfold re
    rw [reindex_block, zeros_prod, readback_block]
    ext x y
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,hu]
    simp only [e.injective.eq_iff]
    rfl
  obtain ⟨W,hw',hW⟩ := decoded_realize hz hv hr
  refine ⟨W,hw',?_⟩
  rw [hW]
  ext x y
  simp [batch]

theorem signed_batch_gates_of_decoder {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) b) (he : Both E b) (hc : Both C g) (hp : Both P a)
    (rows : Finset J → Finset J)
    {f : Pair s → ℂ} (hr : BatchDecoder s t l r B G H C P E rows f)
    {U : Sq (Outputs I J K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y) :
    let d := randomCost s b g a (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    let m := selectorBits s J O K
    let k := (3*l+2*m) + (d+u+d)
    ∃ W, Gates 3 W k (max r (max d v)) ∧
      zeroBlock (batchInit I J O K s B) W = batch t G H (randomMap C P) E rows f := by
  exact batch_from_samples hg he hc hp rows hr hU hu

theorem signed_batch_of_decoder {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) b) (he : Both E b) (hc : Both C g) (hp : Both P a)
    (rows : Finset J → Finset J)
    {f : Pair s → ℂ} (hr : BatchDecoder s t l r B G H C P E rows f)
    {U : Sq (Outputs I J K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y) :
    let d := randomCost s b g a (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    let m := selectorBits s J O K
    let k := (3*l+2*m) + (d+u+d)
    ∃ W, Alphabet W (9*k) (max r (max d v)) ∧
      zeroBlock (batchInit I J O K s B) W = batch t G H (randomMap C P) E rows f := by
  obtain ⟨W,hw,heq⟩ := signed_batch_gates_of_decoder hg he hc hp rows hr hU hu
  exact ⟨W,Alphabet.of_gates hw,heq⟩

end UnitaryQFT.Encoding
