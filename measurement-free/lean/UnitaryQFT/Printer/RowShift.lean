import UnitaryQFT.Printer.LayerSeed

/-! Only the order of the four wires changes between the two shifts. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
  {u : S → Calibration.Cuts} {gs : ∀ i, List (Gate (s i+w i+a i))}
theorem Map.beforeShift (s : S → ℕ) (B : S → Type) [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Map S (fun i => ⇑(Layer.before (s i) (B i))) := by
  constructor
  intro T r l j hj
  apply Fast.either hj
  · intro U q w z hz he
    simp only [he,Layer.before,Equiv.coe_fn_mk]
    apply Fast.either hz
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inl _).inl _
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inr _).inr _
  · intro U q w z hz he
    simp only [he,Layer.before,Equiv.coe_fn_mk]
    apply Fast.either hz
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inr _).inl _
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inl _).inr _

theorem Map.afterShift (s : S → ℕ) (B : S → Type) [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Map S (fun i => ⇑(Layer.after (s i) (B i))) := by
  constructor
  intro T r l j hj
  apply Fast.either hj
  · intro U q w z hz he
    simp only [he,Layer.after,Equiv.coe_fn_mk]
    apply Fast.either hz
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inl _).inr _
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inl _).inl _
  · intro U q w z hz he
    simp only [he,Layer.after,Equiv.coe_fn_mk]
    apply Fast.either hz
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inr _).inl _
    · intro V t u a ha ea
      simp only [ea]
      exact (ha.inr _).inr _


theorem Generates.fromInput (fs : FastNat S s) (B : S → Type)
    [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Generates S (fun i => 78*s i+1) (fun i => Layer.fromInput (s i) (B i)) :=
  (((Generates.add fs).left (fun i => B i × Word (s i))).view
    (Map.afterShift s B)).mono (by intro i; omega)

theorem Generates.toOutput (fs : FastNat S s) (B : S → Type)
    [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Generates S (fun i => 78*s i+1) (fun i => Layer.toOutput (s i) (B i)) := by
  unfold Layer.toOutput
  apply Generates.mono (g:=fun i => 78*s i) _ (fun i => Nat.le_succ _)
  apply Generates.view _ (Map.beforeShift s B)
  apply Generates.left
  exact (Generates.add fs).view (Map.flipSum S _ _)

theorem Generates.prepare (fs : FastNat S s) :
    Generates S (fun i => 2*s i) (fun i => Layer.prepare (s i)) := by
  have E := Generates.mix fs
  exact ((E.left (fun i => Word (s i))).seq (E.right _)).mono (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
