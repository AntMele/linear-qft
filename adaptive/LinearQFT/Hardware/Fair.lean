import LinearQFT.Hardware.Alphabet

/-! Independent Hadamards followed by readout have the exact amplitudes of a uniform string. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {I : Type} [Reg I]

def productH (I : Type) [Reg I] : Sq I :=
  Matrix.of fun b a => ∏ i : Pos I, hadamard (atBit b i) (atBit a i)

def scanH (I : Type) [Reg I] : Readout 0 (productH I) 1 where
  wire := Equiv.refl _
  time _ := 0
  gate _ _ := hadamard
  cost _ _ := Gates.H
  causal _ _ _ _ := rfl
  row _ _ := rfl

def tosses (x : Frame I) :=
  scan x (Equiv.refl _) (order I) fun _ i => [.H (x i)]

theorem tosses_scan (x : Frame I) : Scans x (productH I) (tosses x) := by
  have hh : Ordered x (scanH I) (order I) (fun _ i => [.H (x i)]) := by
    refine ⟨lists I,?_,fun _ _ => Emit.H,fun _ _ _ _ => rfl⟩
    exact (lists I).1.imp (fun _ => le_rfl)
  exact hh.scans

theorem tosses_cost (x : Frame I) (i : I) : Cost (tosses x i) (2*width I) := by
  have he := Cost.loop (g := 2) (order I)
    (fun j => [Pulse.H (x j),Pulse.read (x j) (atBit i j)])
    (fun _ => ⟨by simp [allowed],le_rfl⟩)
  rw [(lists I).length,mul_comm] at he
  exact he

theorem productH_zero [Fintype I] [Nonempty I] (i : I) :
    productH I i (zeros I) = ↑(Real.sqrt ((Law.uniform I).mass i)) := by
  have h : Fintype.card I = 2^width I := by
    rw [Fintype.card_congr (Reg.enc (A := I)),Fintype.card_fun,Fintype.card_bool]
    rfl
  simp [productH,hadamard,Law.uniform,h,Real.sqrt_inv,← sc_digits]
  simp [sc,width]

end LinearQFT.Hardware
