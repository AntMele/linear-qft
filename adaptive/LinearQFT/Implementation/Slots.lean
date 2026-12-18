import LinearQFT.Stream.Lift
import LinearQFT.Implementation.Circuit

/-!
Physical inputs to Figure 2. Both procedures accept a pair of registers
entangled with other systems. Their restrictions to product inputs recover
the branch formulas in Injection and Transfer.
-/

noncomputable section
namespace LinearQFT.Inject
open Resource Matrix Finset

variable {a p b q : ℕ}

section
variable {A : Type} [Fintype A] [DecidableEq A]

def interact (f g : A → Word p) : Sq (A × Pair p) := perm (addS g) * perm (addR f)

def coupleUse (f g : A → Word p) : Process (A × Pair p) A :=
  ⟨Pair p, fun o => diagonal (correction f g o) *
    ((readRight A (Pair p)).K o * interact f g)⟩

theorem coupleUse_tp (f g : A → Word p) : (coupleUse f g).TP := by
  intro x
  change (∑ o : Pair p, len ((diagonal (correction f g o) *
    ((readRight A (Pair p)).K o * interact f g)) *ᵥ x)^2) = _
  have he (o : Pair p) (u : Ket A) : len (diagonal (correction f g o) *ᵥ u) = len u :=
    diagonal_iso (norm_correction _ _ _) u
  have hi : IsIso (interact f g) := (perm_iso _).mul (perm_iso _)
  simp only [← mulVec_mulVec, he]
  exact (readRight_tp (A := A) (B := Pair p) (interact f g *ᵥ x)).trans
    (congrArg (· ^ 2) (hi x))

def coupleSlot (f g : A → Word p) : Slot p A := ⟨coupleUse f g, coupleUse_tp f g⟩

theorem coupleUse_branch (f g : A → Word p) (v : Ket (Pair p)) (o : Pair p) :
    (coupleUse f g).K o * appendKet A v = (coupling f g v).K o := by
  simp only [coupleUse, coupling, interact, beforeRead, Matrix.mul_assoc]

theorem coupleSlot_supplied (f g : A → Word p) (v : Ket (Pair p)) :
    ((coupleSlot f g).supplied v) = coupling f g v := by
  change Process.mk (Pair p) _ = Process.mk (Pair p) _
  congr 1
  exact funext (coupleUse_branch f g v)

end

def adjacentSlot (b q : ℕ) : Slot (2*b) (Word b × Word q) :=
  coupleSlot (leftInput b q) (rightInput b q)

theorem adjacentSlot_exact (b q : ℕ) :
    ((adjacentSlot b q).supplied (choi (2*b))).Exact
      (diagonal (Function.uncurry (Blocks.retained b))) := by
  rw [adjacentSlot, coupleSlot_supplied]
  exact adjacent_exact b q

def insertPlus (a p : ℕ) : Op (Word a × Pair p) (Pair a × Pair p) :=
  onLeft (appendKet (Word a) (plus a)) (Pair p)

theorem insertPlus_iso (a p : ℕ) : IsIso (insertPlus a p) :=
  (append_iso (len_plus a)).onLeft _

theorem insertPlus_product (a : ℕ) (v : Ket (Pair p)) :
    insertPlus a p * appendKet (Word a) v =
      appendKet (Pair a) v * appendKet (Word a) (plus a) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, append_product, insertPlus, left_product,
    append_product _ v]

def blockUse (a p : ℕ) : Process (Word a × Pair p) (Word a) :=
  ⟨Pair p × Word a, fun ⟨o,t⟩ => (transfer a).K t *
    ((coupleUse (firstAddend p a) (secondAddend p a)).K o * insertPlus a p)⟩

theorem blockUse_tp (a p : ℕ) : (blockUse a p).TP := by
  intro x
  let C := coupleUse (firstAddend p a) (secondAddend p a)
  change (∑ z : Pair p × Word a,
    len (((transfer a).K z.2 * (C.K z.1 * insertPlus a p)) *ᵥ x)^2) = _
  rw [Fintype.sum_prod_type]
  have hr (y : Ket (Pair a)) : (∑ t : Word a, len ((transfer a).K t *ᵥ y)^2) =
      len y^2 := transfer_tp a y
  simp only [← mulVec_mulVec, hr]
  exact (coupleUse_tp _ _ (insertPlus a p *ᵥ x)).trans
    (congrArg (· ^ 2) (insertPlus_iso a p x))

def blockSlot (a p : ℕ) : Slot p (Word a) := ⟨blockUse a p, blockUse_tp a p⟩

theorem blockSlot_supplied (a : ℕ) (v : Ket (Pair p)) :
    ((blockSlot a p).supplied v) = block a v := by
  change Process.mk (Pair p × Word a) _ = Process.mk (Pair p × Word a) _
  congr 1
  funext ⟨o,t⟩
  change ((transfer a).K t * ((coupleUse (firstAddend p a) (secondAddend p a)).K o *
    insertPlus a p)) * appendKet (Word a) v = (block a v).K (o,t)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, insertPlus_product, ← Matrix.mul_assoc
    ((coupleUse _ _).K o), coupleUse_branch]
  rfl

theorem blockSlot_exact (h : a ≤ p) :
    ((blockSlot a p).supplied (choi p)).Exact (qft a) := by
  rw [blockSlot_supplied]
  exact block_exact h

end LinearQFT.Inject
