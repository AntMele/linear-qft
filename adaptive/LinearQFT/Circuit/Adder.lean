import LinearQFT.Circuit.Half

/-!
A recursive ripple-carry circuit. Each bit uses a majority gate before
the recursive call and uncomputes the carry while writing the sum
afterwards. This is the MAJ/UMA construction of Cuccaro et al.
-/

noncomputable section
namespace LinearQFT.Circuit
open Resource

namespace Adder

def firstLast (z : Three) : Three := (z.1, z.2 ^^ z.1.1)
def firstSecond (z : Three) : Three := ((z.1.1, z.1.2 ^^ z.1.1), z.2)
def lastSecond (z : Three) : Three := ((z.1.1, z.1.2 ^^ z.2), z.2)
def majorityStep (z : Three) : Three := ((z.1.1 ^^ (z.1.2 && z.2), z.1.2), z.2)

def maj (z : Three) := majorityStep (firstLast (firstSecond z))
def uma (z : Three) := lastSecond (firstLast (majorityStep z))

theorem maj_apply (a b c : Bool) : maj ((a,b),c) = ((carryBit a b c, b ^^ a),c ^^ a) := rfl

theorem uma_maj (a b c : Bool) : uma (maj ((a,b),c)) = ((a,lowSum a b c),c) := by
  cases a <;> cases b <;> cases c <;> decide

variable {P : ℕ}

theorem firstLast_cost : Reversible P firstLast 1 0 :=
  (Reversible.cnot.left Bool).view (Wiring.swapLast _ _ _)

theorem firstSecond_cost : Reversible P firstSecond 1 0 := Reversible.cnot.left Bool

theorem lastSecond_cost : Reversible P lastSecond 1 0 :=
  ((Reversible.cnot.view (Wiring.comm _ _)).right Bool).view (Wiring.assoc _ _ _)

theorem majority_cost (hp : 3 ≤ P) : Reversible P majorityStep 19 0 :=
  (toffoli hp).view ((Wiring.assoc _ _ _).trans (Wiring.comm _ _))

theorem maj_cost (hp : 3 ≤ P) : Reversible P maj 21 0 :=
  (firstSecond_cost.seq firstLast_cost).seq (majority_cost hp)

theorem uma_cost (hp : 3 ≤ P) : Reversible P uma 21 0 :=
  ((majority_cost hp).seq firstLast_cost).seq lastSecond_cost

/-- Two high words followed by the two low bits and incoming carry. -/
def gather (p : ℕ) : Pair p × Three ≃ Pair (p+1) × Bool :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (pack p) (pack p))) (Equiv.refl _))

theorem gather_wire (p : ℕ) : Wiring (gather p) := by
  apply (Wiring.assoc _ _ _).symm.trans
  refine Wiring.prod (Wiring.trans ?_ ((pack_wire p).prod (pack_wire p))) (Wiring.refl _)
  rintro ((i|i)|(i|i))
  · exact ⟨Sum.inl (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩

def zoom (p : ℕ) : Pair p × Three ≃ (Pair p × Bool) × (Bool × Bool) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans (Equiv.prodAssoc _ _ _).symm

theorem zoom_wire (p : ℕ) : Wiring (zoom p) :=
  ((Wiring.refl _).prod (Wiring.assoc _ _ _)).trans (Wiring.assoc _ _ _).symm

def step {p : ℕ} (z : Pair p × Three) : Pair p × Three :=
  ((z.1.1,withCarry z.1.1 z.1.2 (maj z.2).1.1), uma (maj z.2))

theorem step_correct {p : ℕ} (z : Pair p × Three) :
    gather p (step z) = carryAdd (gather p z) := by
  rcases z with ⟨⟨x,y⟩,⟨a,b⟩,c⟩
  change ((pack p (x,(uma (maj ((a,b),c))).1.1),
      pack p (withCarry x y (carryBit a b c),(uma (maj ((a,b),c))).1.2)),
      (uma (maj ((a,b),c))).2) =
    ((pack p (x,a),withCarry (pack p (x,a)) (pack p (y,b)) c), c)
  rw [uma_maj]
  simp only [pack_add]

theorem carry_cost (hp : 3 ≤ P) (p : ℕ) :
    Reversible P (carryAdd (p := p)) (42*p) 0 := by
  induction p with
  | zero =>
    have hz (x : Word 0) : x = 0 := by
      apply ZMod.val_injective _
      have h := ZMod.val_lt x
      simp at h
      simpa using h
    apply Reversible.skip.change
    rintro ⟨⟨x,y⟩,c⟩
    change ((x,y),c) = ((x,withCarry x y c),c)
    rw [hz (withCarry x y c), hz y]
  | succ p ih =>
    have h : Reversible P (step (p := p)) (21+42*p+21) 0 :=
      (((maj_cost hp).right _).seq ((ih.left _).view (zoom_wire p))).seq ((uma_cost hp).right _)
    rw [show 42*(p+1) = 21+42*p+21 by omega]
    apply (h.view (gather_wire p).symm).change
    intro z
    rw [Equiv.symm_symm, step_correct, Equiv.apply_symm_apply]

end Adder

variable {P : ℕ}

theorem add_cost (hp : 3 ≤ P) (p : ℕ) :
    Reversible P (fun z : Pair p => (z.1,z.2+z.1)) (42*p+1) 1 :=
  (Adder.carry_cost hp p).clean (fun z => by rw [zeros_bool, carryAdd_false])

theorem sub_cost (hp : 3 ≤ P) (p : ℕ) :
    Reversible P (fun z : Pair p => (z.1,z.2-z.1)) (42*p+1) 1 :=
  (add_cost hp p).inverse (fun z => by simp)

end LinearQFT.Circuit
