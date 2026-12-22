import HexagonV2.Arithmetic.CompareTree
import HexagonV2.Physical.Constants

/-!
# Comparison at arbitrary widths and against arbitrary thresholds
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

theorem widened (x : Word s) (h : s ≤ n) : (widen n x).val = x.val := by
  rw [widen,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem comparison_cost :
    ∃ c : ℕ, ∀ s, Computes (verdict (s:=s)) (c*(s+1)) (c*(Nat.clog 2 s+1)) := by
  obtain ⟨C,h⟩ := comparison_tree
  refine ⟨4*C+40,fun s => ?_⟩
  let k := Nat.clog 2 s
  have hn : s ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hw := (pick_widen (2^k) s).compute
  have ht := (hw.tensor hw).seq (h k)
  apply (ht.mono ?_ ?_).change
  · intro x
    simp [verdict,widened _ hn]
  · have hh : 2^k ≤ 2*(s+1) := (round_length s).1
    have hu := Nat.mul_le_mul_right C (show 2*2^k-1 ≤ 4*(s+1) by omega)
    simp only [width_word]
    ring_nf at hu ⊢
    omega
  · rw [max_self]
    unfold k
    ring_nf
    omega

theorem ge_cost :
    ∃ c : ℕ, ∀ s t, Computes (fun x : Word s => decide (t ≤ x.val))
        (c*(s+1)) (c*(Nat.clog 2 s+1)) := by
  obtain ⟨C,h⟩ := comparison_cost
  refine ⟨C+50,fun s t => ?_⟩
  by_cases ht : t < 2^s
  · have hp := (Computes.copy (Word s)).fork (Computes.const _ (t:Word s))
    have ht' := ((hp.seq (h s)).seq (Pick.fst Bool Bool).compute).seq negate
    apply (ht'.mono ?_ ?_).change
    · intro x
      by_cases he : x.val < t
      · simp [verdict,ZMod.val_natCast,Nat.mod_eq_of_lt ht,he,he.not_ge]
      · simp [verdict,ZMod.val_natCast,Nat.mod_eq_of_lt ht,he,le_of_not_gt he]
    · simp only [width_word,width_bool]
      ring_nf
      omega
    · ring_nf
      omega
  · apply ((Computes.const (Word s) false).mono (by simp; nlinarith) (by nlinarith)).change
    intro x
    have hx : x.val < t := (ZMod.val_lt x).trans_le (by omega)
    simp [hx.not_ge]

end HexagonV2.Arithmetic
