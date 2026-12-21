import Bridge.Main

open ConstOverheadCompile.Main Filter Polynomial LinearQFT LinearQFT.Bridge

-- Check the complete statement separately so that adding a premise fails the build.
example (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n+a)),
      (B.maxGates : ℝ) ≤ C*n ∧
      (asProcess B).diamond (fourierChannel n) ≤ (p.eval (n:ℝ))⁻¹ ∧
      DiamondClose B.dataChannelRef (qftTarget n) (p.eval (n:ℝ))⁻¹ :=
  clifford_t_qft p hd hl

#print axioms ConstOverheadCompile.Main.theorem_1
#print axioms LinearQFT.Prove2Me.compile_linear
#print axioms LinearQFT.Bridge.physical
#print axioms LinearQFT.Bridge.all_tests
#print axioms LinearQFT.Bridge.compile_scheduled
#print axioms LinearQFT.Bridge.clifford_t_qft
#print axioms ConstOverheadCompile.Main.theorem_9
#print axioms ConstOverheadCompile.Main.AdaptiveCircuit.maxGates
#print axioms ConstOverheadCompile.Main.AdaptiveCircuit.dataChannelRef
#print axioms ConstOverheadCompile.Main.DiamondClose

-- Check each result transitively, including every imported proof it uses.
open Lean in
run_cmd do
  for decl in [``ConstOverheadCompile.Main.theorem_1, ``LinearQFT.Prove2Me.compile_linear,
      ``LinearQFT.Bridge.physical, ``LinearQFT.Bridge.all_tests,
      ``LinearQFT.Bridge.compile_scheduled, ``LinearQFT.Bridge.clifford_t_qft] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
