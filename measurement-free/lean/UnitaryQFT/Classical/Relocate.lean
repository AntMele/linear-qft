import UnitaryQFT.Classical.Gate
import UnitaryQFT.Classical.InverseList

/-! A short transform and its inverse can be placed on any ordered
subset of the available wires, leaving the other wires undisturbed. -/
namespace UnitaryQFT.Preprocessing
open Matrix LinearQFT LinearQFT.Circuit
variable {n N : ℕ}

def Gate.relocate (e : Fin n ↪ Fin N) : Gate n → Gate N
  | .H i => .H (e i)
  | .T i => .T (e i)
  | .CNOT i j h => .CNOT (e i) (e j) (fun he => h (e.injective he))

end UnitaryQFT.Preprocessing
