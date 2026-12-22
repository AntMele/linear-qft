import HexagonV2.Physical.Pick

/-!
# Computing with scratch registers

Keep intermediate results until the whole classical computation is
complete. Thus sequential composition adds the costs even when we need
a clean reversible circuit at the end. The same budget bounds both
the list length and the total width of outputs and temporary registers.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

inductive Computes (f : A → B) (g d : ℕ) : Prop
  | mk {R : Type} [Reg R] [Fintype R] [DecidableEq R]
      {F : A × B × R → A × B × R} (c : Moves F g d)
      (w : width B + width R ≤ g)
      (eq : ∀ x, ∃ z, F (x,zeros B,zeros R) = (x,f x,z)) : Computes f g d

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

theorem Pick.compute (h : Pick f) : Computes f (10*width B) 9 := by
  refine .mk ((h.moves.left Unit).view (Wiring.assoc A B Unit).symm |>.mono
    (by omega) le_rfl) (by simp; omega) ?_
  intro x
  exact ⟨(),congrArg (fun z : A × B => (z.1,z.2,())) (toggle_zero f x)⟩

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem layout_zero {e : A ≃ B} (he : Wiring e) : e (zeros A) = zeros B := by
  apply bit_ext
  intro i
  obtain ⟨j,hj⟩ := he i
  rw [hj,at_zero,at_zero]

namespace Computes

omit [Fintype A] [Fintype B] in
theorem mono (hf : Computes f g d) (hg : g ≤ a) (hd : d ≤ b) : Computes f a b := by
  obtain ⟨h,w,eq⟩ := hf
  exact .mk (h.mono hg hd) (w.trans hg) eq

omit [Fintype A] [Fintype B] in
theorem change {v : A → B} (hf : Computes f g d) (he : ∀ x, f x = v x) :
    Computes v g d := (funext he : f = v) ▸ hf

omit [Fintype A] [Fintype B] [Fintype C] in
theorem input (hf : Computes f g d) {e : C ≃ A} (he : Wiring e) :
    Computes (fun x => f (e x)) g d := by
  obtain @⟨R,_,_,_,F,h,w,eq⟩ := hf
  refine .mk (h.view (he.prod (Wiring.refl (B × R)))) w ?_
  intro x
  obtain ⟨z,hz⟩ := eq (e x)
  exact ⟨z,by simp [hz]⟩

omit [Fintype A] [Fintype B] [Fintype C] in
theorem output (hf : Computes f g d) {e : B ≃ C} (he : Wiring e) :
    Computes (fun x => e (f x)) g d := by
  obtain @⟨R,_,_,_,F,h,w,eq⟩ := hf
  refine .mk (h.view ((Wiring.refl A).prod (he.symm.prod (Wiring.refl R)))) ?_ ?_
  · rwa [← eq_width e]
  intro x
  obtain ⟨z,hz⟩ := eq x
  exact ⟨z,by simp [layout_zero he.symm,hz]⟩

omit [Fintype A] [Fintype B] in
theorem direct {F : A × B → A × B} (h : Moves F g d)
    (w : width B ≤ g) (eq : ∀ x, F (x,zeros B) = (x,f x)) : Computes f g d := by
  refine .mk ((h.left Unit).view (Wiring.assoc A B Unit).symm) (by simpa) ?_
  intro x
  exact ⟨(),congrArg (fun z : A × B => (z.1,z.2,())) (eq x)⟩

theorem copy (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun x : A => x) (width A*9) 9 :=
  direct (duplicate A) (by omega) (toggle_zero _)

theorem zero (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
    [DecidableEq B] : Computes (fun _ : A => zeros B) (width B) 0 :=
  direct ((Moves.same (A × B)).mono (Nat.zero_le _) le_rfl) le_rfl (fun _ => rfl)

end Computes
end HexagonV2.Physical
