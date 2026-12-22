import UnitaryQFT.Printer.Fixed
import UnitaryQFT.Wired.Mean

/-! The sign test scans consecutive digit positions and the two adjacent carry wires. The digit function must itself be computable in polylogarithmic time. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Amplifier Listing.Control
variable {S T : Frame} {n m k g w : S → ℕ} {a b c : ∀ i, Fin (n i)}
  {h : ∀ i, a i ≠ b i} {u : ∀ i, a i ≠ c i} {v : ∀ i, b i ≠ c i}
  {l o : S → Bool} {digits : ∀ _i : S, ℕ → Bool}

namespace Lists

theorem borrow (x : Fast S a) (y : Fast S b) (z : Fast S c)
    (h : ∀ i, a i ≠ b i) (u : ∀ i, a i ≠ c i) (v : ∀ i, b i ≠ c i) (d : Fast S l) :
    Lists S (fun _ => 55) (fun i => step (a i) (b i) (c i) (h i) (u i) (v i) (l i)) := by
  apply Lists.branch d.test
  · intro T r t hr
    simp only [step,hr,if_true]
    exact (((notGate (z.pull t)).append (notGate (y.pull t))).append
      (toff (x.pull t) (y.pull t) (z.pull t) _ _ _)).append (notGate (y.pull t))
  · intro T r t hr
    simp only [step,hr]
    exact (((notGate (x.pull t)).append
      (toff (x.pull t) (y.pull t) (z.pull t) _ _ _)).append
      (notGate (x.pull t))).mono (fun _ => by decide)

theorem oneDigit (s : FastNat S m) (t : Map S digits) (j : FastNat S k) :
    Lists S (fun _ => 55) (fun i => staged (m i) (digits i) (k i)) := by
  apply Lists.branch (P:=fun i => k i < m i) (j.lt s)
  · intro T r z hr
    simp only [staged,hr,dif_pos]
    apply borrow _ _ _ _ _ _ ((t.app j.fast).pull z)
    · exact Fast.byValue (j.pull z)
    · exact Fast.byValue ((s.add j).pull z)
    · exact Fast.byValue ((s.add (j.add (FastNat.const S 1))).pull z)
  · intro T r z hr
    simp only [staged,hr]
    exact (Lists.empty T _).mono (fun _ => Nat.zero_le _)

theorem initialFlag (s : FastNat S m) (b : Fast S l) :
    Lists S (fun _ => 6) (fun i =>
      if l i then Amplifier.notGate (flag (m i) 0 (Nat.zero_le _)) else []) := by
  apply Lists.branch b.test
  · intro T r z hr
    simp only [hr,if_true]
    exact notGate (Fast.byValue (s.pull z))
  · intro T r z hr
    simp only [hr]
    exact (Lists.empty T _).mono (fun _ => Nat.zero_le _)

theorem lastFlag (x : Fast S a) (b : Fast S l) :
    Lists S (fun _ => 16) (fun i => applyFlag (a i) (l i)) := by
  apply Lists.branch b.test
  · intro T r z hr
    simp only [applyFlag,hr,if_true]
    exact ((notGate (x.pull z)).append (powT (x.pull z) 4)).append (notGate (x.pull z))
  · intro T r z hr
    simp only [applyFlag,hr]
    exact (powT (x.pull z) 4).mono (fun _ => by decide)

theorem compare (s : FastNat S m) (b : Fast S l) (d : Fast S o) (t : Map S digits) :
    Lists S (fun i => 440*m i + 64)
      (fun i => compareSign (m i) (l i) (o i) (digits i)) := by
  have scan : Lists S (fun i => 6+m i*55) (fun i => sweep (m i) (l i) (digits i) (m i)) :=
    (initialFlag s b).append ((Lists.naturals s).flatMap (FastNat.const S 55) fun z _ j =>
      oneDigit (s.pull z) (t.pull z) j.nat)
  have f : Fast S (fun i => flag (m i) (m i) le_rfl) := Fast.byValue (s.add s)
  exact ((scan.append (lastFlag f d)).append scan.backwards).mono fun _ => by omega

end Lists

end UnitaryQFT.Preprocessing.Wired.Printer
