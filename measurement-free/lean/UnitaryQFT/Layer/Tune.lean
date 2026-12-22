import UnitaryQFT.Layer.Seed

/-! Expose the block simulated by the classical algorithm, multiplied by its selected scalar. -/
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


variable (gs : List (Gate (s+w+a)))


def tuned (u : Cuts) (m : ℕ) :=
  let v := seq (left (seed gs) (Word m)) (right (tune u m) _)
  let t := view v (packing (Word s × Word w) (wordOrder a) (wordOrder m))
  view t (packing (Word s) (wordOrder w) (wordOrder (a+m)))

noncomputable def target (u : Cuts) (m : ℕ) :=
  let M := onRight _ (scalar u m) * onLeft (active gs) (Word m)
  packed (packed M (wordOrder a) (wordOrder m)) (wordOrder w) (wordOrder (a+m))

theorem tuned_size (u : Cuts) (m : ℕ) :
    Size (tuned gs u m) (gs.length + 2000010*(m+1)) :=
  ((((seed_size gs).left (Word m)).seq ((tune_size u m).right _)).view _).view _

theorem tuned_has (hu : u.Valid m) : Has (tuned gs u m) (target gs u m) := by
  have h := ((seed_has gs).left (Word m)).seq ((tune_has hu).right _)
  exact (h.view _ _ (pack_ok _ _)).view _ _ (pack_ok _ _)

theorem target_iso (u : Cuts) (m : ℕ) : IsIso (target gs u m) :=
  ((((scalar_iso u m).onRight _).mul ((active_iso gs).onLeft _)).coords
    (reshape _ (wordOrder a) (wordOrder m)) _).coords (reshape _ (wordOrder w) (wordOrder (a+m))) _

theorem target_block (u : Cuts) (m : ℕ) :
    zeroBlock (init (Word s) (zeros _)) (target gs u m) =
      u.val m • Calibration.Fourier.core gs := by
  unfold target
  rw [block,block]
  ext x y
  rw [read_block,read_block,read_block,zeros_word,zeros_word,zeros_word,separate_entry,
      active_entry,scalar_entry,Matrix.smul_apply,smul_eq_mul,mul_comm]

end Layer

end UnitaryQFT.Preprocessing.Wired
