import UnitaryQFT.Printer.Pool

/-! The elementary replacements have fixed lengths. Their address fields are supplied by the program for the operands. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


open Listing.Control
variable {S T : Frame} {n m k g w : S → ℕ} {a b c : ∀ i, Fin (n i)}
  {h : ∀ i, a i ≠ b i} {u : ∀ i, a i ≠ c i} {v : ∀ i, b i ≠ c i}

namespace Lists

theorem powT (x : Fast S a) (k : ℕ) :
    Lists S (fun _ => k) (fun i => Control.powT (a i) k) :=
  replicate x.phase k

theorem notGate (x : Fast S a) :
    Lists S (fun _ => 6) (fun i => Amplifier.notGate (a i)) :=
  ((single x.hadamard).append (powT x 4)).append (single x.hadamard)

theorem cnot (x : Fast S a) (y : Fast S b) (h : ∀ i, a i ≠ b i) :
    Lists S (fun _ => 1) (fun i => [Gate.CNOT (a i) (b i) (h i)]) :=
  single (x.cnot y h)

theorem xorT (x : Fast S a) (y : Fast S b) (h : ∀ i, a i ≠ b i) :
    Lists S (fun _ => 9) (fun i => Control.xorT (a i) (b i) (h i)) :=
  ((cnot x y h).append (powT y 7)).append (cnot x y h)

theorem tripleT (x : Fast S a) (y : Fast S b) (z : Fast S c)
    (u : ∀ i, a i ≠ c i) (v : ∀ i, b i ≠ c i) :
    Lists S (fun _ => 5) (fun i => Control.tripleT (a i) (b i) (c i) (u i) (v i)) :=
  (((cnot x z u).append (cnot y z v)).append (powT z 1)).append
    ((cnot y z v).append (cnot x z u))

theorem ccz (x : Fast S a) (y : Fast S b) (z : Fast S c)
    (h : ∀ i, a i ≠ b i) (u : ∀ i, a i ≠ c i) (v : ∀ i, b i ≠ c i) :
    Lists S (fun _ => 35) (fun i => Control.ccz (a i) (b i) (c i) (h i) (u i) (v i)) :=
  ((((((powT x 1).append (powT y 1)).append (powT z 1)).append
    (xorT x y h)).append (xorT x z u)).append (xorT y z v)).append (tripleT x y z u v)

theorem toff (x : Fast S a) (y : Fast S b) (z : Fast S c)
    (h : ∀ i, a i ≠ b i) (u : ∀ i, a i ≠ c i) (v : ∀ i, b i ≠ c i) :
    Lists S (fun _ => 37) (fun i => Control.toff (a i) (b i) (c i) (h i) (u i) (v i)) :=
  ((single z.hadamard).append (ccz x y z h u v)).append (single z.hadamard)

theorem ct (x : Fast S a) (y : Fast S b) (z : Fast S c)
    (h : ∀ i, a i ≠ b i) (u : ∀ i, a i ≠ c i) (v : ∀ i, b i ≠ c i) :
    Lists S (fun _ => 75) (fun i => Control.ct (a i) (b i) (c i) (h i) (u i) (v i)) :=
  ((toff x y z h u v).append (powT z 1)).append (toff x y z h u v)

theorem ch (x : Fast S a) (y : Fast S b) (h : ∀ i, a i ≠ b i) :
    Lists S (fun _ => 19) (fun i => Control.ch (a i) (b i) (h i)) :=
  ((((((powT y 6).append (single y.hadamard)).append (powT y 7)).append
    (cnot x y h)).append (powT y 1)).append (single y.hadamard)).append (powT y 2)

theorem spread (fn : FastNat S n) :
    Lists S n (fun i => Listing.spread (n i)) :=
  (range fn).map (φ:=fun _ => Gate.H) ⟨fun _ _ h => h.hadamard⟩

end Lists

end UnitaryQFT.Preprocessing.Wired.Printer
