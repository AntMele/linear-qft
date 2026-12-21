import UnitaryQFT.Classical.Uniform
import UnitaryQFT.Classical.SelectSeed
import UnitaryQFT.Classical.Repeated
import UnitaryQFT.Calibration.Joint

/-! Small execution tests. The proof audit is independent of these examples. -/
open UnitaryQFT.Preprocessing

private def controlledH : List (Gate 2) :=
  List.replicate 6 (.T 1) ++ [.H 1] ++ List.replicate 7 (.T 1) ++
    [.CNOT 0 1 (by decide), .T 1, .H 1, .T 1, .T 1]

private def check (tag : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError ("Failed " ++ tag))
  IO.println ("Passed " ++ tag)

/- A four-bit Fourier circuit with two rotations omitted.
   It uses wire 4 to compute, phase and uncompute the AND of 3 and 1. -/
private def cphase (i j : Fin 5) (h : i ≠ j) : List (Gate 5) :=
  [.T i,.T j,.CNOT i j h] ++ List.replicate 7 (.T j) ++ [.CNOT i j h]

private def andBit : List (Gate 5) :=
  [.H 4,.CNOT 1 4 (by decide)] ++ List.replicate 7 (.T 4) ++
  [.CNOT 3 4 (by decide),.T 4,.CNOT 1 4 (by decide)] ++ List.replicate 7 (.T 4) ++
  [.CNOT 3 4 (by decide),.T 1,.T 4,.H 4,.CNOT 3 1 (by decide),.T 3] ++
  List.replicate 7 (.T 1) ++ [.CNOT 3 1 (by decide)]

private def fourBit : List (Gate (4+1+0)) :=
  [.H 3] ++ cphase 3 2 (by decide) ++ andBit ++ [.T 4] ++ andBit ++
  [.H 2] ++ cphase 2 1 (by decide) ++ [.H 1] ++ cphase 1 0 (by decide) ++
  [.H 0,.CNOT 0 3 (by decide),.CNOT 3 0 (by decide),.CNOT 0 3 (by decide),
   .CNOT 1 2 (by decide),.CNOT 2 1 (by decide),.CNOT 1 2 (by decide)]

/- The omitted phases give β = (5 + X^13 + X^14 + X^15)/8 at X = exp(2πi/16).
   With h = (2158 + 620 X^4)/4096, expand 3 hβ - 4 (hβ)² conj(hβ)
   modulo X^8 + 1 and clear the denominator 2^45. -/
private def expected : List ℤ :=
  [27656281814336, -829795153088, -208537784640, 437724749248,
   8793697866304, -4654397806528, -4193254158720, -3819144619008]

def main : IO Unit := do
  check "one-qubit Fourier transform" ((plainData 1).accept 8 (a := 0) [.H 0])
  check "reject the identity" (! (plainData 1).accept 1 (a := 0) [])
  check "controlled Fourier transform" ((controlledData 1).accept 8 (a := 0) controlledH)
  check "reject a missing control" (! (controlledData 1).accept 2 (a := 0) [.H 1])
  let gs := Generate.trial (plainData 1) 1 1
  check "finite search" (gs == [.H 0])
  check "binary round trip" (Binary.decode 2 (Binary.write controlledH) == some controlledH)
  check "one-bit product phase" (Seed.checkDiagonal 1 (Seed.select 3 1))
  let p : Schedule.Packet 3 := .fwd [⟨0,2,1⟩]
  let result := Schedule.deliver ([.H 0,.CNOT 0 1 (by decide)] : List (Gate 2)) [p]
  check "translated addresses" (Binary.decode 3 result.1 == some [.H 1,.CNOT 1 2 (by decide)])

  let r := (Calibration.Fourier.runPlan (s := 4) (a := 0) (w := 1) fourBit 12).out
  check "Fourier calibration cuts" ((r.cuts.a,r.cuts.b,r.cuts.c) == (2817,3476,4096))
  let reduced := (List.range 8).map fun i => r.poly i - r.poly (i+8)
  check "Fourier calibration polynomial" (r.exp >= 45 &&
    reduced == expected.map (fun x => x * 2^(r.exp-45)))
