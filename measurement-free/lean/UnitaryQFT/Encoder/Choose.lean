import UnitaryQFT.Encoder.Levels

/-! Pad an arbitrary input to the first admissible width. Both circuit directions are selected by the same finite program, independently of the arithmetic word length. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

def index (r : Reader) (n : ℕ) := (Nat.clog 2 n + 1 - r.start)/2

theorem index_le (r : Reader) (n : ℕ) : n ≤ width r (index r n) := by
  rw [width,← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  unfold index
  omega

theorem width_le (r : Reader) (n : ℕ) :
    width r (index r n) ≤ width r 0 + 4*n := by
  cases h : index r n with
  | zero => omega
  | succ p =>
    rw [width_step]
    have hn : width r p < n := by
      rw [width,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      unfold index at h
      omega
    omega

def cap (r : Reader) := 1 + 4097*(width r 0 + 4)

def output (r : Reader) (n : ℕ) := extent r (index r n)

theorem width_ratio (r : Reader) {n : ℕ} (hn : 0 < n) :
    width r (index r n) ≤ (width r 0 + 4)*n := by
  rw [add_mul]
  exact (width_le r n).trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _)

theorem output_le (r : Reader) {n : ℕ} (hn : 0 < n) : output r n ≤ cap r * n := by
  apply (extent_le _ _).trans
  apply (Nat.mul_le_mul_left 2 (width_ratio r hn)).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold cap
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

def padInto (r : Reader) (e : Index I) : I ↪ Fin (width r (index r e.count)) :=
  e.name.symm.toEmbedding.trans (embed (index_le r e.count))

def build (r : Reader) (e : Index I) : Net I (Fin (output r e.count)) :=
  (Net.inject e (padInto r e)).link (Index.fin _) (tower r (index r e.count))

theorem build_prints (K : Seed) (e : Index I) (hn : 0 < e.count) :
    let r := standard K
    ∃ A : Matrix (Fin (output r e.count)) I ℤ,
      (build r e).Prints A (cap r * e.count) ∧ Distance (rate K) A := by
  let r := standard K
  obtain ⟨A,hA,hD⟩ := tower_prints K (index r e.count)
  refine ⟨A * Batch.padding (padInto r e),?_,?_⟩
  · apply ((Net.inject_prints e (padInto r e)).link hA (Index.fin _)).mono
    change e.count+4096*width r (index r e.count)+width r (index r e.count) ≤ cap r*e.count
    rw [cap,add_mul,one_mul,mul_assoc]
    have := width_ratio r hn
    omega
  · intro x hx
    rw [← mulVec_mulVec]
    apply le_trans _ (hD _ (by rw [wt_padding];exact hx))
    rw [Fintype.card_fin,e.card]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (index_le r _)) (rate_pos K).le

end Encoder

end UnitaryQFT.Preprocessing.Wired
