import HexagonV2.Arithmetic.Natural

/-!
# Comparing a binary count with a fixed threshold

After adding the offset in one extra bit, the high bit is one
precisely when we exceed the threshold.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

def offset (s t : ℕ) := 2^s - 1 - t

theorem top (k x : ℕ) (h : x < 2^(k+1)) :
    x.testBit k = decide (2^k ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_succ] at h
  by_cases hx : 2^k ≤ x
  · have hh : x / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa) (by omega)
    simp [hh,hx]
  · simp [Nat.div_eq_of_lt (by omega : x < 2^k),hx]

theorem read_top (x : Word s) (t : ℕ) :
    (!bit (widen (s+1) x + (offset s t : Word (s+1))) s) = decide (x.val ≤ t) := by
  have hx : x.val < 2^s := ZMod.val_lt x
  have hp : x.val + offset s t < 2^(s+1) := by rw [pow_succ]; unfold offset; omega
  unfold widen
  rw [← Nat.cast_add,bit_cast _ (by omega),top _ _ hp]
  unfold offset
  by_cases h : x.val ≤ t
  · simp [h,show ¬2^s ≤ x.val+(2^s-1-t) by omega]
  · simp [h,show 2^s ≤ x.val+(2^s-1-t) by omega]

theorem proj (A : Type) [Reg A] [Fintype A] [DecidableEq A] (i : Pos A) :
    Computes (fun x => atBit x i) 9 9 := by
  have h : Moves (toggle (fun x => atBit x i)) 9 9 :=
    Moves.atom (copy_subset (P:=3) (f:=fun x => atBit x i)
      (fun _ => .inr ⟨i,fun _ => rfl⟩) univ)
  exact .direct h (by simp) (toggle_zero _)

theorem negate : Computes (fun b => !b) 18 18 :=
  compute_move (Moves.atom Reversible.x)

theorem compare_cost (s t : ℕ) :
    Computes (fun x : Word s => decide (x.val ≤ t)) (480*(s+1)) (480*(s+1)) := by
  have add := compute_move (Moves.atom (add_constant le_rfl (offset s t : Word (s+1))))
  have h := ((((pick_widen (s+1) s).compute.seq add).seq
    (proj (Word (s+1)) (⟨s,by omega⟩ : Fin (s+1)))).seq negate)
  exact (h.change (fun x => read_top x t)).mono
    (by simp only [width_word]; omega) (by omega)

end HexagonV2.Arithmetic
