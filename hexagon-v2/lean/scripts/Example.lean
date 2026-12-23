import HexagonV2.Uniform.Output

/-!
Run the two parallel generators at n = m = 1. This small example
prints the wires of each physical layer, checks the expected gate
counts and writes the binary packets. The proof for all widths and
precisions is in HexagonV2.Uniform.Bridge.
-/

open HexagonV2 HexagonV2.Uniform HexagonV2.Printing UnitaryQFT.Preprocessing

def showGate {n : ℕ} : Gate n → String
  | .H i => s!"H({i.val})"
  | .T i => s!"T({i.val})"
  | .CNOT i j _ => s!"CNOT({i.val},{j.val})"

def examplePlan {n : ℕ} (title : String) (p : Numbered n) (expected : ℕ) : IO Unit := do
  unless p.gates.length == expected do
    throw <| IO.userError s!"{title} gate count changed"
  let bits := encode p.gates
  unless (decode bits).isSome do throw <| IO.userError "Decoder rejected the packet"
  IO.println s!"{title}   auxiliary wires = {p.auxiliary}   gates = {p.gates.length}   layers = {p.layers.length}"
  for layer in p.layers do
    IO.println ("  " ++ String.intercalate "  " (layer.map showGate))
  IO.println <| "  " ++ String.mk (bits.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let (p,c) := lists 1 1
  examplePlan "QFT" p 1
  examplePlan "Controlled QFT" c 19
