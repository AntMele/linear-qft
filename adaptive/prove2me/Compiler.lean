import Specialization

#print axioms ConstOverheadCompile.Main.theorem_1
#print axioms LinearQFT.Prove2Me.compile_linear
#print axioms ConstOverheadCompile.Main.theorem_9
#print axioms ConstOverheadCompile.Main.AdaptiveCircuit.maxGates
#print axioms ConstOverheadCompile.Main.AdaptiveCircuit.dataChannelRef
#print axioms ConstOverheadCompile.Main.DiamondClose

-- Check both results transitively, including every imported proof they use.
open Lean in
run_cmd do
  for decl in [``ConstOverheadCompile.Main.theorem_1, ``LinearQFT.Prove2Me.compile_linear] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
