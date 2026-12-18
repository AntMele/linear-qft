import LinearQFT.Hardware.Read
import LinearQFT.Hardware.Fair

/-! Realize a complete random word by physical operations, with no free coin instruction. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A I : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg I] [Fintype I] [Nonempty I]
  {S : Set Wire} {x : Frame A} {y : Frame I}

def sampleTape (y : Frame I) (i : I) := clear y (order I) ++ tosses y i

omit [Fintype I] [Nonempty I] in
theorem sample_cost (y : Frame I) (i : I) : Cost (sampleTape y i) (3*width I) :=
  ((Cost.clears y).append (tosses_cost y i)).mono (by omega)

theorem sample (x : Frame A) (hy : Owned S y) :
    Exec S S x x (draw A I) (sampleTape (I := I) y) := by
  classical
  let G := fun _ : Unit => measureRight A (productH I)
  let u := fun _ : Unit => tosses y
  have h := (reset x hy).bind (G := G) (u := u) fun _ =>
    (Exec.read (S := S \ Set.range y) (x := x) (tosses_scan y)).finish
      (Set.diff_union_of_subset hy.2)
  let e : I ≃ Σ _ : Unit, I :=
    ⟨fun i => ⟨(),i⟩,fun i => i.2,fun _ => rfl,by intro j; cases j; rfl⟩
  refine h.rename (G := draw A I) e ?_
  intro i
  change _ = (measureRight A (productH I)).K i * zeroIn A I
  rw [measured_basis,productH_zero]
  rfl

end LinearQFT.Hardware
