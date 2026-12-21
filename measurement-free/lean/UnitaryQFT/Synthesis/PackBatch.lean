import UnitaryQFT.Encoding.Decoder
import UnitaryQFT.Synthesis.Parallel

/-! Accounting for the persistent registers used to compute a batch. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y B : Type} [Reg X] [Reg Y] [Reg B] [Fintype X] [Fintype Y] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B] {m g a c : ℕ}

theorem pack_entrance {W : Sq (Staged X Y B × Word m)} {U : Sq X}
    (hw : Gates 3 W g a) (hu : zeroBlock (entrance X Y (zeros B) m) W = U)
    (hg : g ≤ c) (ha : a ≤ c) (hc : width Y + width B + 1 + m ≤ c) :
    Compiles U c := by
  let e := (Wiring.assoc X Y B).symm
  have he := (Wiring.assoc X (Y × B) Bool).symm.trans (e.prod (Wiring.refl Bool))
  have hs := (Wiring.assoc X ((Y × B) × Bool) (Word m)).symm.trans
    (he.prod (Wiring.refl (Word m)))
  apply Compiles.of_aux (hw.view hs) (by simp only [width_prod,width_bool,width_word]; omega) hg ha
  intro i j
  rw [← hu,entrance_clean,zeroBlock]
  simp [Matrix.mul_apply,move,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ),zeros_prod,
    zeros_bool,zeros_word]

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {s n d b l : ℕ}

theorem arithmetic_cost (hs : 1 ≤ s) (hn : 1 ≤ n) :
    randomCost s n n n n n n n ≤ 50000*n*s := by
  simp only [randomCost,extraCost,shiftCost,skewCost,writeCost,addBudget]
  nlinarith [Nat.mul_le_mul_right s hn,Nat.mul_le_mul_left n hs]

theorem arithmetic_mono {i j o k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (ho : o ≤ n) (hk : k ≤ n)
    (hs : 1 ≤ s) (hn : 1 ≤ n) :
    randomCost s n n n i j o k ≤ 50000*n*s := by
  apply le_trans _ (arithmetic_cost hs hn)
  simp only [randomCost,extraCost,shiftCost,skewCost,writeCost]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem storage_cost (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    (ho : Fintype.card O ≤ n) (hk : Fintype.card K ≤ n) (hs : 1 ≤ s) (hn : 1 ≤ n) :
    selectorBits s J O K ≤ 5*n*s ∧
      width (Payload J O K s) + width (LocalWork I J K s (Word b)) + 1 +
        selectorBits s J O K ≤ 15*n*s+b := by
  have h₁ := Nat.mul_le_mul_right s hi
  have h₂ := Nat.mul_le_mul_right s hj
  have h₃ := Nat.mul_le_mul_right s hk
  have h₄ := Nat.le_mul_of_pos_right n hs
  simp only [Payload,LocalWork,V,Outputs,Input,width_prod,width_word,width_array,width_bool,
    selectorBits,mul_one]
  rw [Nat.mul_comm s (Fintype.card J),Nat.mul_comm s (Fintype.card K)]
  simp only [Nat.mul_assoc]
  omega

end UnitaryQFT.Encoding
