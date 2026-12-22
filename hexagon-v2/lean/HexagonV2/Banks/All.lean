import HexagonV2.Banks.Low
import HexagonV2.Banks.High
import HexagonV2.Banks.Digit
import HexagonV2.Banks.Cost

/-!
# Preparing the three tables for the correction labels

A single constant bounds the width, gate count and depth costs of all
three preparations. The proof uses the coordinate change on a copy
only in the output case.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Banks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem banks : ∃ c, Banks c := by
  obtain ⟨a,ha⟩ := output_move
  refine ⟨price a,?_⟩
  intro p q t g m D u hp hqt hq _ hg hb _ hd hm hu _ S
  have ht : t < q := by omega
  have hpu : p ≤ u := by omega
  have h := hq.trans hm.symm
  have hw := in_width hq hpu
  have hz := table_width hm hpu
  cases S with
  | low =>
    have hu' := hq.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hpu)
    obtain ⟨f,hf,he⟩ := low_table h hu'
    refine ⟨f,hf.mono ?_ ?_,fun x => low_ok ht h hd hm hu' x (f x) (he x)⟩
    · rw [price_width]; omega
    · rw [price_depth]; omega
  | high =>
    obtain ⟨f,hf,he⟩ := high_table u h (ha q g hg)
    obtain ⟨hw',hd'⟩ := move_budget hp hqt hq hpu hb a
    refine ⟨f,hf.mono ?_ ?_,fun y => high_ok ht h hd hm y (f y) (he y)⟩
    · rw [price_width]
      rw [mul_assoc] at hw'
      omega
    · rw [price_depth]
      rw [mul_assoc 2049] at hd'
      omega
  | digit =>
    have hf := Computes.const (In q g) (digitTable p m D u)
    refine ⟨_,hf.mono ?_ ?_,fun x i l _ => digit_ok hm hu x i l⟩
    · rw [price_width]; omega
    · rw [price_depth]; omega

end HexagonV2.Ports
