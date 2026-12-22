import UnitaryQFT.Layer.Scalar
import UnitaryQFT.Layer.Repack

/-! The ordinary seed list acts on every wire of the simulation, including its workspace. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

open Calibration BitPlans BitPlans.Code
variable {m j : ℕ} {u : Cuts}


def seedOrder (s w a : ℕ) :=
  joinOrder (Calibration.Fourier.order s w) (wordOrder a)

variable (gs : List (Gate (s+w+a)))

def seed := literal (a:=0) (seedOrder s w a) gs

noncomputable def active :=
  (run gs).submatrix (config (seedOrder s w a) 0) (config (seedOrder s w a) 0)

theorem seed_has : Has (seed gs) (active gs) := literal_has _ _
theorem seed_size : Size (seed gs) gs.length := by
  simpa only [zero_add] using literal_size (a:=0) (seedOrder s w a) gs

theorem active_iso : IsIso (active gs) := by
  let e := seedOrder s w a
  let f := (word e).trans (bitsEquiv _)
  have he : config e 0 = f := by
    funext x i
    rw [encode, line_eq]
    rw [show plainWires (s+w+a) = wordOrder _ from rfl,wordOrder,config_word]
    rfl
  change IsIso ((run gs).submatrix (config e 0) (config e 0))
  rw [he]
  exact (run_iso _).coords _ _

theorem active_zero (x : Word s) :
    config (seedOrder s w a) 0 ((x,0),0) = Calibration.Fourier.input w a x := by
  rw [Calibration.Fourier.input_eq]
  let e := Calibration.Fourier.order s w
  have hh (i : Pos ((Word s × Word w) × Word a)) :
      config (seedOrder s w a) 0 ((x,0),0) (seedOrder s w a i) =
      atBit ((x,(0:Word w)),(0:Word a)) i :=
    (initial_holds (seedOrder s w a) 0).read _ i
  funext k
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=s+w) (n:=a)).surjective k
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (hh (.inl j)).trans ((initial_holds e a).read (x,0) j).symm
  | inr i =>
    exact (hh (.inr i)).trans ((bit_zero _).trans (by simp [config]))

theorem active_entry (x y : Word s) :
    active gs ((x,0),0) ((y,0),0) = Calibration.Fourier.core gs x y := by
  rw [active,submatrix_apply,active_zero,active_zero]
  rfl

end Layer

end UnitaryQFT.Preprocessing.Wired
