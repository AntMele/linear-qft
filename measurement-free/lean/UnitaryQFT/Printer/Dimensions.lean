import UnitaryQFT.Printer.Attenuation
import UnitaryQFT.Printer.DigitPages

/-! The subword width and number of pairs are computed from the dyadic precision. All logarithms are integer logarithms. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}

theorem FastNat.exponent (fp : FastNat S p) :
    FastNat S (fun i => Dyadic.exponent (p i)) :=
  (FastNat.const S 2).clog ((FastNat.const S 256).mul fp.succ)

theorem Tiny.exponent (fp : FastNat S p) :
    Tiny S (fun i => Dyadic.exponent (p i)) :=
  ((FastNat.const S 256).mul fp.succ).bits.clog _

theorem FastNat.wordWidth (fp : FastNat S p) :
    FastNat S (fun i => Dyadic.wordWidth (p i)) :=
  fp.exponent.two (Tiny.exponent fp)

theorem Tiny.wordWidth (tp : Tiny S p) :
    Tiny S (fun i => Dyadic.wordWidth (p i)) :=
  ((Tiny.const S 512).product tp.inc).le (fun _ => (Dyadic.word_range _).2)

theorem FastNat.pairs (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Dyadic.pairIndex (p i)) :=
  ((fp.sub fp.exponent.succ).two (tp.le (fun _ => Nat.sub_le ..))).sub (.const S 1)

theorem FastNat.count (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Outer.count (p i)) :=
  (FastNat.const S 2).mul (fp.pairs tp).succ

theorem FastNat.side (C : ℕ) (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Calibration.side C (p i)) := by
  let d := divisor (Seed.exponent C)
  exact ((FastNat.const S 2).log (fp.succ.div (.const S d))).two
    (tp.inc.le (fun _ => (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)))

theorem FastNat.resolution (fp : FastNat S p) :
    FastNat S (fun i => Fourier.resolution (p i)) :=
  (FastNat.const S 8).mul fp.wordWidth

theorem Tiny.resolution (tp : Tiny S p) :
    Tiny S (fun i => Fourier.resolution (p i)) :=
  (Tiny.const S 8).product tp.wordWidth

theorem FastNat.levelIndex (R : Encoder.Reader) (fn : FastNat S n) :
    FastNat S (fun i => Encoder.index R (n i)) :=
  ((((FastNat.const S 2).clog fn).succ).sub (.const S R.start)).div (.const S 2)

theorem Tiny.levelIndex (R : Encoder.Reader) (fn : FastNat S n) :
    Tiny S (fun i => Encoder.index R (n i)) :=
  (fn.bits.clog (fun _ => 2)).inc.le
    (fun _ => (Nat.div_le_self _ _).trans (Nat.sub_le ..))

theorem FastNat.extent (R : Encoder.Reader) (fk : FastNat S k) (tk : Tiny S k) :
    FastNat S (fun i => Encoder.extent R (k i)) := by
  apply FastNat.iterate (x:=fun _ => Encoder.extent R) fk tk
  · exact .const S _
  · intro T r l j fj hj prev
    have V := (tk.pull l.toOver).le (y:=j) fun i => (hj i).le
    simp only [Encoder.extent]
    exact (fj.succ.width R V.inc).add (prev.add (fj.width R V))
  · intro T r l j fj hj
    have V := (tk.pull l.toOver).le hj
    exact ((FastNat.const T 2).mul (fj.width R V)).bits.le fun i => Encoder.extent_le R (j i)

theorem FastNat.output (R : Encoder.Reader) (fn : FastNat S n) :
    FastNat S (fun i => Encoder.output R (n i)) :=
  (fn.levelIndex R).extent R (Tiny.levelIndex R fn)

theorem FastNat.span (R : Encoder.Reader) (fn : FastNat S n) :
    FastNat S (fun i => Encoder.span R (n i)) :=
  ((fn.add fn).output R).add (fn.add fn)

theorem FastNat.rows (R : Encoder.Reader) (fn : FastNat S n) :
    FastNat S (fun i => (Encoder.rowsOf R (n i)).count) :=
  (FastNat.const S 3).mul ((FastNat.const S 2).mul (fn.span R))

theorem FastNat.multiplicity (z : Inner.Setup) (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Outer.power z (p i)) :=
  (fp.count tp).add ((fp.count tp).rows z.reader)

end UnitaryQFT.Preprocessing.Wired.Printer
