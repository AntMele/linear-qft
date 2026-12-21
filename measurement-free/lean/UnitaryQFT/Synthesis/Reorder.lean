import UnitaryQFT.Synthesis.Approx
import UnitaryQFT.Paper.Accuracy

/-! Error and gate cost of marking and unmarking the odd layer, and
normalizing the comparison block for the prescribed dyadic parameters. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {q k p a b c : ℕ} {d e f : ℝ}

theorem approx_comparisons (even : q/2 + q/2 = q)
    (ho : ApproxBlock (scanPairs (oddLocal q k false) (k+1)) a d)
    (he : ApproxBlock (scanPairs (evenLocal q k) (k+1)) b e)
    (hf : ApproxBlock (finalWords q k) c f) :
    ApproxBlock (comparisonBlock q k) (a+b+c+6*(q*(2*(k+1)))) (d+e+f) := by
  have ht := ApproxBlock.of_gate (tag_cost k even)
  rw [max_eq_left (Nat.zero_le _)] at ht
  have hm : ApproxBlock (markedOdd q k) (k*(q/2) + (a + k*(q/2))) d := by
    have hu := (odd_layer_iso q k).onLeft (Flags q k)
    have hv := (tag_cost k even).iso
    have hd := ht.mul ((ho.left (Flags q k)).mul ht (iso_op_le hv)) (iso_op_le (hu.mul hv))
    rw [add_zero,zero_add] at hd
    convert hd using 1
    ext x y
    rw [move_perm, perm_mul, ← move_perm, move_col]
    rfl
  have mi : IsIso (markedOdd q k) :=
    ((odd_layer_iso q k).onLeft (Flags q k)).coords _ _
  have h := (((hf.mul he (iso_op_le (even_layer_iso q k))).left (Flags q k)).mul hm
    (iso_op_le mi)).hide
  rw [flags_zero,flags_width] at h
  have hw := h.wire (pack_wire q k false) (pack_wire q k true)
  have heq : (zeroBlock (init (Pairs q k) (0 : Flags q k)) (withFlags q k)).submatrix
      (pack q k false) (pack q k true) = comparisonBlock q k := by
    rw [← comparison_block q k even]
    ext x y
    rw [submatrix_apply, read_block]
    rfl
  change ApproxBlock ((zeroBlock _ (withFlags q k)).submatrix _ _) _ _ at hw
  rw [heq,width_word] at hw
  exact hw.mono (by nlinarith [Nat.mul_le_mul_left k (show q/2 ≤ q by omega)]) (by linarith)

namespace Dyadic
theorem coefficient_bound (hp : 16 ≤ p) :
    ‖(63/64:ℂ)^2 * Inverse.normalizer (wordWidth p) (pairIndex p) (cutoff p)‖ ≤ 1 := by
  obtain ⟨_,even,_,hl,hq,hk,width,_,hj,_⟩ := parameters hp
  have ht := (Inverse.normalize_overlap even rfl hl hq width hk hj
    (finalWords _ _) (finalWords_gram _ _)).1
  rw [norm_mul]
  exact mul_le_one₀ (by norm_num) (norm_nonneg _) ht

theorem normalize_cost (hp : 16 ≤ p) (l : ℕ)
    (h : ApproxBlock (comparisonBlock (wordWidth p) (pairIndex p)) a d) :
    ApproxBlock (normalized (wordWidth p) (pairIndex p) (cutoff p))
      (1206*(l+7)+a) (1/(2:ℝ)^l + d) :=
  h.scale (coefficient_bound hp) l

end Dyadic
end UnitaryQFT
