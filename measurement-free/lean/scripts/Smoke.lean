import UnitaryQFT.Classical.Uniform
import UnitaryQFT.Classical.SelectSeed
import UnitaryQFT.Classical.Repeated

/-! Small execution tests. The proof audit is independent of these examples. -/
open UnitaryQFT.Preprocessing

private def controlledH : List (Gate 2) :=
  List.replicate 6 (.T 1) ++ [.H 1] ++ List.replicate 7 (.T 1) ++
    [.CNOT 0 1 (by decide), .T 1, .H 1, .T 1, .T 1]

private def check (tag : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError ("Failed " ++ tag))
  IO.println ("Passed " ++ tag)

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
