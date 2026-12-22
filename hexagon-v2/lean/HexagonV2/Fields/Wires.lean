import HexagonV2.Fields.Eval

/-!
# Extracting the fields of a slot

Every word or flag below reads a disjoint set of its input positions.
The shift flag is a Boolean function of the two product-type bits.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

namespace Wires

private theorem read {f : Field p → B} (i : Pos B → Pos (Field p))
    (hi : Function.Injective i)
    (he : ∀ x j, atBit (f x) j = atBit x (i j)) (hw : width B ≤ 6*(p+1)) :
    Linear p 60 f := by
  have hp : Pick f := ⟨⟨fun j => Sum.inl (i j),
    fun _ _ h => hi (Sum.inl.inj h)⟩,he⟩
  exact Cost.of_comp hp.compute (by omega) (by omega)

theorem live (p : ℕ) : Linear p 60 (fun x : Field p => x.1.1) := by
  apply read (B:=Bool) (fun i => Sum.inl (Sum.inl i))
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) (fun _ _ => rfl)
  simp only [width_bool]
  omega

theorem filling (p : ℕ) : Linear p 60 (fun x : Field p => x.1.2) := by
  apply read (B:=Bool) (fun i => Sum.inl (Sum.inr i))
    (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)) (fun _ _ => rfl)
  simp only [width_bool]
  omega

theorem group (p : ℕ) : Linear p 60 (fun x : Field p => x.2.1) := by
  apply read (B:=Word p) (fun i => Sum.inr (Sum.inl i))
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fun _ _ => rfl)
  simp only [width_word]
  omega

theorem high (p : ℕ) : Linear p 60 (fun x : Field p => hi x.2.2.1) := by
  apply read (B:=Bool) (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))) (fun _ _ => rfl)
  simp only [width_bool]
  omega

theorem negative (p : ℕ) : Linear p 60 (fun x : Field p => neg x.2.2.1) := by
  apply read (B:=Bool) (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))
    (fun _ _ h => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))) (fun _ _ => rfl)
  simp only [width_bool]
  omega

theorem wordIndex (p : ℕ) : Linear p 60 (fun x : Field p => x.2.2.1.2.1) := by
  apply read (B:=Word p) (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))))
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))) (fun _ _ => rfl)
  simp only [width_word]
  omega

theorem leftIndex (p : ℕ) : Linear p 60 (fun x : Field p => x.2.2.1.2.2.1) := by
  apply read (B:=Word p) (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl i))))))
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))))) (fun _ _ => rfl)
  simp only [width_word]
  omega

theorem rightIndex (p : ℕ) : Linear p 60 (fun x : Field p => x.2.2.1.2.2.2) := by
  apply read (B:=Word p) (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr i))))))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))))) (fun _ _ => rfl)
  simp only [width_word]
  omega

theorem digit (p : ℕ) : Linear p 60 (fun x : Field p => x.2.2.2) := by
  apply read (B:=Word (p+5)) (fun i => Sum.inr (Sum.inr (Sum.inr i)))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (fun _ _ => rfl)
  simp only [width_word]
  omega

theorem shifted :
    ∃ c : ℕ, ∀ p : ℕ, Linear p c (fun x : Field p => shift x.2.2.1) := by
  obtain ⟨a,ha⟩ := Local.boolean (fun z : Bool × Bool => !z.1 && z.2)
  exact ⟨60+60+a,fun p => ((high p).fork (negative p)).seq (Cost.single (Scale.word p) ha)⟩

end Wires

end HexagonV2.Ports
