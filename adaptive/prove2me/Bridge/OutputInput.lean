import LinearQFT.Fourier.Bits
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit

noncomputable section
namespace LinearQFT.Bridge
open QAlgorithms

/-- Write the n-bit integer on the data wires and initialize all a auxiliary wires to zero. -/
def input (n a : ℕ) : Op (Word n) (Qubits (n+a)) :=
  Matrix.of fun z x => if z = Fin.append (bitsEquiv n x) (fun _ : Fin a => false) then 1 else 0

end LinearQFT.Bridge
