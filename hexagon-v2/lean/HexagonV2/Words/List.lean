import HexagonV2.Words.Family
import HexagonV2.Physical.Printed

/-!
# Gate lists for the short Fourier transforms

The same numbered list satisfies the gate, wire, depth, joint and
diamond bounds. It may be printed in any chosen order of the data bits.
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

theorem printed_batches :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r n : ℕ) (e : Pos (ListWord I s) ≃ Fin n),
      8 ≤ q → 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q →
      r ≤ 3*q*Fintype.card I →
      ∃ (a : ℕ) (l : List (Gate (n+a))), a ≤ C*(Fintype.card I*q) ∧
        l.length ≤ C*(Fintype.card I*q) ∧ Scheduled l (C*q) ∧
        Meets l e (transform I s) (2*(1/2^r)) := by
  obtain ⟨C,hC⟩ := short_batches
  refine ⟨2*C,?_⟩
  intro I _ _ _ q s r n e hq hs hw hn hr
  obtain ⟨a,l,ha,hg,hd,hm⟩ := (hC I q s r hq hs hw hn hr).printed e le_rfl
  rw [mul_assoc,mul_assoc]
  refine ⟨a,l,ha,hg,?_,hm⟩
  obtain ⟨layers,h₁,h₂,h₃⟩ := hd
  exact ⟨layers,h₁,h₂,by omega⟩

end HexagonV2.Words
