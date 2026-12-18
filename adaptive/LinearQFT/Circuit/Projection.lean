import LinearQFT.Circuit.Adder

/-!
Copy a specified list of individual input bits or constants into a fresh
register. Copying means XOR into a target, including on entangled inputs.
Each target bit uses at most one CNOT or X gate.
-/

noncomputable section
namespace LinearQFT.Circuit
open Finset

variable {A B C : Type} [Reg A] [Reg B] [Reg C]

/-- Every bit is a constant or one specified source bit. -/
def Projection (f : A → B) : Prop :=
  ∀ j : Pos B, (∃ c : Bool, ∀ x, atBit (f x) j = c) ∨ ∃ i : Pos A, ∀ x, atBit (f x) j = atBit x i

namespace Projection

theorem const (b : B) : Projection (fun _ : A => b) := fun j => .inl ⟨atBit b j,fun _ => rfl⟩
theorem self (A : Type) [Reg A] : Projection (fun x : A => x) := fun j => .inr ⟨j,fun _ => rfl⟩
theorem fst : Projection (fun x : A × B => x.1) := fun j => .inr ⟨Sum.inl j,fun _ => rfl⟩
theorem snd : Projection (fun x : A × B => x.2) := fun j => .inr ⟨Sum.inr j,fun _ => rfl⟩

theorem comp {f : A → B} {g : B → C} (hg : Projection g) (hf : Projection f) :
    Projection (fun x => g (f x)) := by
  intro j
  rcases hg j with ⟨c,hc⟩|⟨k,hk⟩
  · exact .inl ⟨c,fun x => hc _⟩
  rcases hf k with ⟨c,hc⟩|⟨i,hi⟩
  · exact .inl ⟨c,fun x => (hk _).trans (hc x)⟩
  · exact .inr ⟨i,fun x => (hk _).trans (hi x)⟩

theorem scaledWord (a p d : ℕ) : Projection (fun x : Word a => scaled p d x.val) := by
  intro j
  change Fin p at j
  have he (x : Word a) : bit (scaled p d x.val) j =
      (decide (p-d ≤ j.val) && bit x (j.val-(p-d))) := by
    have hh : scaled p d x.val = ↑(x.val * 2^(p-d) : ℕ) := by
      simp [scaled,mul_comm]
    rw [hh, bit_cast _ j.isLt, Nat.testBit_mul_two_pow]; rfl
  by_cases h : p-d ≤ j.val
  · by_cases hi : j.val-(p-d) < a
    · exact .inr ⟨(⟨_,hi⟩ : Fin a),fun x => by simpa [h] using he x⟩
    · exact .inl ⟨false,fun x => by simpa [h,bit_high x (le_of_not_gt hi)] using he x⟩
  · exact .inl ⟨false,fun x => by simpa [h] using he x⟩

theorem widen (a p : ℕ) : Projection (fun x : Word a => (x.val : Word p)) := by
  simpa [scaled] using scaledWord a p p

end Projection

def xorSubset (S : Finset (Pos B)) (z w : B) : B :=
  Reg.enc.symm fun j => if j ∈ S then atBit z j ^^ atBit w j else atBit z j

@[simp] theorem xorSubset_bit (S : Finset (Pos B)) (z w : B) (j : Pos B) :
    atBit (xorSubset S z w) j = if j ∈ S then atBit z j ^^ atBit w j else atBit z j := by
  unfold xorSubset atBit
  rw [Equiv.apply_symm_apply]

theorem xorSubset_zero (w : B) : xorSubset univ (zeros B) w = w :=
  bit_ext (fun _ => by simp)

theorem xorSubset_again (w : B) : xorSubset univ w w = zeros B :=
  bit_ext (fun _ => by simp)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {P : ℕ}

theorem bit_control {f : A → Bool} (h : (∃ c, ∀ x, f x = c) ∨
    ∃ i : Pos A, ∀ x, f x = atBit x i) :
    Reversible P (fun z : A × Bool => (z.1,z.2 ^^ f z.1)) 1 0 := by
  rcases h with ⟨c,hc⟩|⟨i,hi⟩
  · cases c with
    | false =>
      apply (Reversible.skip.mono (by decide : 0 ≤ 1) le_rfl).change
      intro z; simp [hc]
    | true =>
      apply (Reversible.x.right A).change
      intro z; simp [hc]
  · have hcirc := (((Reversible.cnot (P := P)).left _).view (Wiring.swapLast _ _ _)).view
      ((Wiring.single i).prod (Wiring.refl Bool))
    apply hcirc.change
    rintro ⟨z,t⟩
    change ((singleOut i).symm ((singleOut i z).1,(singleOut i z).2),t ^^ atBit z i) =
      (z,t ^^ f z)
    rw [Prod.mk.eta, Equiv.symm_apply_apply, hi]

theorem copy_bit {f : A → B} (h : Projection f) (j : Pos B) :
    Reversible P (fun z : A × B => (z.1,xorSubset {j} z.2 (f z.1))) 1 0 := by
  have hcirc := ((bit_control (f := fun x => atBit (f x) j) (P := P) (h j)).left _).view
    (((Wiring.refl A).prod (Wiring.single j)).trans (Wiring.assoc _ _ _).symm)
  apply hcirc.change
  rintro ⟨x,y⟩
  change (x,(singleOut j).symm (atBit y j ^^ atBit (f x) j,(singleOut j y).2)) =
    (x,xorSubset {j} y (f x))
  congr 1
  apply (singleOut j).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp
  · funext i; simp [i.property]

theorem copy_subset {f : A → B} (h : Projection f) (S : Finset (Pos B)) :
    Reversible P (fun z : A × B => (z.1,xorSubset S z.2 (f z.1))) S.card 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty]
    apply Reversible.skip.change
    rintro ⟨x,y⟩
    exact Prod.ext rfl (bit_ext (fun i => by simp))
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj]
    apply (ih.seq (copy_bit h j)).change
    rintro ⟨x,y⟩
    refine Prod.ext rfl (bit_ext fun i => ?_)
    by_cases hi : i = j
    · subst i; simp [hj]
    · simp [hi]

end LinearQFT.Circuit
