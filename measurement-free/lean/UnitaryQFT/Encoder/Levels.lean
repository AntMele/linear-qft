import UnitaryQFT.Encoder.Fold

/-! At successive levels the input length grows by a factor of four. The extra words needed for the two calls to the compressor therefore form a geometric series. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

def extent (r : Reader) : ℕ → ℕ
  | 0 => width r 0
  | p+1 => width r (p+1)+(extent r p + width r p)

theorem extent_le (r : Reader) (p : ℕ) : extent r p ≤ 2*width r p := by
  induction p with
  | zero => rw [extent];omega
  | succ p ih => rw [extent,width_step];omega

theorem room (r : Reader) (p : ℕ) : extent r p ≤ width r (p+1) := by
  rw [width_step]
  have := extent_le r p
  omega

def tower (r : Reader) : ∀ p : ℕ, Net (Fin (width r p)) (Fin (extent r p))
  | 0 => Net.same (Index.fin _)
  | p+1 => stepNet (room r p) (tower r p) (compressorNet r p)

theorem initial_distance (K : Seed) :
    Distance (rate K) (1 : Matrix (Fin (width (standard K) 0)) (Fin (width (standard K) 0)) ℤ) := by
  intro x hx
  have hn := width_pos (standard K) 0
  have hr : rate K ≤ 1 / (width (standard K) 0 : ℝ) := by
    rw [width_eq]
    exact min_le_right _ _
  rw [one_mulVec,Fintype.card_fin]
  calc
    _ ≤ (1 / (width (standard K) 0 : ℝ)) * width (standard K) 0 :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = 1 := div_mul_cancel₀ _ (by positivity)
    _ ≤ _ := by exact_mod_cast hx

theorem tower_prints (K : Seed) (p : ℕ) :
    let r := standard K
    ∃ A : Matrix (Fin (extent r p)) (Fin (width r p)) ℤ,
      (tower r p).Prints A (4096*width r p) ∧ Distance (rate K) A := by
  induction p with
  | zero =>
    exact ⟨_,(Net.same_prints (Index.fin (width (standard K) 0))).mono
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4096)),initial_distance K⟩
  | succ p ih =>
    obtain ⟨A,ha,hd⟩ := ih
    obtain ⟨C,hc,he⟩ := compressor_prints K p
    have hu := room (standard K) p
    have ht := width_step (standard K) p
    exact ⟨_,step_prints hu ht (extent_le _ _) ha hc,step_distance hu ht (min_le_left _ _) hd he⟩

end Encoder

end UnitaryQFT.Preprocessing.Wired
