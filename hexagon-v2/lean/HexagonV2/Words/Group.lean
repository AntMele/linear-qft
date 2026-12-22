import HexagonV2.Words.Amplify

/-!
# Collecting the per-word zero blocks

The data qubits of all the copies are placed first. Projecting the work
registers onto zero then gives the Kth power of the one-word coefficient.
-/

noncomputable section
namespace HexagonV2.Words
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Simulation HexagonV2.Twice HexagonV2.Checks
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype W] [DecidableEq W] [Reg W]
  {I : Type} [Fintype I] [DecidableEq I] {F G : Sq A}
  {q k K l u g s p a b d : ℕ} {η ε : ℝ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Erase HexagonV2.Arithmetic

open HexagonV2.Boost HexagonV2.Correction HexagonV2.PerWord
variable {c r : ℕ} {z : ℝ}

def groupLayout (I B : Type) (s : ℕ) :
    (ListWord I s × (I → B)) ≃ (I → Single s × B) :=
  ((flatten I (Word s)).symm.prodCongr (Equiv.refl _)).trans (Twice.pack I (Single s) B)

theorem group_layout (I B : Type) [Fintype I] [DecidableEq I] [Reg B] (s : ℕ) :
    Wiring (groupLayout I B s) :=
  ((flatten_layout I (Word s)).symm.prod (Wiring.refl _)).trans (PassCost.packs _ _ _)

def grouped (I : Type) [Fintype I] [DecidableEq I] (U : Sq (Single s × B)) :=
  Twice.reorder (groupLayout I B s) (many I U)

theorem group_cost {U : Sq (Single s × B)} (h : Batch I q U k η) :
    Approx (grouped I U) (k*(Fintype.card I*q)) (k*q) η :=
  Approx.reorder h (group_layout I B s)

theorem group_block {U : Sq (Single s × B)}
    (he : zeroBlock (init (Single s) (zeros B)) U = (z:ℂ) • transform Unit s) :
    zeroBlock (init (ListWord I s) (zeros (I → B))) (grouped I U) =
      ((z ^ Fintype.card I:ℝ):ℂ) • transform I s := by
  ext x y
  rw [Taylor.init_entry,grouped,reorder_entry,zeros_array]
  have hi (a b : Word s) : U ((fun _ => a),zeros B) ((fun _ => b),zeros B) = (z:ℂ)*qft s a b := by
    have hu := congrFun (congrFun he (fun _ => a)) (fun _ => b)
    rw [Taylor.init_entry] at hu
    simpa [transform,LinearQFT.parallel] using hu
  change (∏ i : I, U ((fun _ => x i),zeros B) ((fun _ => y i),zeros B)) =
    ((z ^ Fintype.card I:ℝ):ℂ) * ∏ i : I, qft s (x i) (y i)
  simp [hi,prod_mul_distrib]

end HexagonV2.Words
