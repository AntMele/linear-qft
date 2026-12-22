import HexagonV2.Depth.Events
import UnitaryQFT.Arithmetic.Gradient

/-!
# Three Fourier inputs

Replacing a character by its six most significant phase bits costs
at most 1/8 in vector norm. For a power-of-two frequency those six bits
depend on at most six input wires.
-/
noncomputable section
namespace HexagonV2.Inputs
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT.Arithmetic
open scoped ComplexConjugate

variable {n : ℕ}

def input (x : Word n) := qft n *ᵥ basis x

theorem unit (x : Word n) : len (input x) = 1 :=
  (qft_iso n _).trans (len_basis _)

theorem ideal (x : Word n) : qft n *ᵥ input x = basis (-x) := by
  have inv : input x = (qft n)ᴴ *ᵥ basis (-x) := by
    funext y
    simp only [input,mul_basis]
    rw [conjTranspose_apply,qft_apply,qft_apply,
      Complex.star_def,map_mul,conj_sc,← χ_neg,mul_neg,neg_neg,mul_comm y]
  rw [inv,mulVec_mulVec,qft_cogram,one_mulVec]

def phase (a : ℕ) (y : Word n) := χ (high 6 (y * 2^a))

theorem close (hn : 6 ≤ n) (a : ℕ) :
    len (input ((2:Word n)^a) - diagonal (phase a) *ᵥ input (0 : Word n)) ≤ 1/8 := by
  let f (y : Word n) := χ (y * 2^a)
  have he : input ((2:Word n)^a) = diagonal f *ᵥ input (0 : Word n) := by
    funext y
    simp [input,mul_basis,diag_vec,qft_apply,f,mul_comm]
  have h : Near (diagonal f) (diagonal (phase a)) (1/8) := by
    refine diagonal_near (by norm_num) (fun y => ?_)
    rw [norm_sub_rev]
    exact (high_error hn (y * 2^a)).trans (by norm_num)
  rw [he]
  simpa only [unit,mul_one] using h.apply (input (0 : Word n))

def index (hn : 6 ≤ n) (a : ℕ) (i : Fin 6) : Fin n :=
  ⟨i.val + (n-6) - a,by omega⟩

def window (hn : 6 ≤ n) (a : ℕ) := univ.image (index hn a)

theorem window_card (hn : 6 ≤ n) (a : ℕ) : (window hn a).card ≤ 6 :=
  card_image_le.trans (by simp)

theorem bit_product (a : ℕ) (y : Word n) {i : ℕ} (hi : i < n) :
    bit (y * 2^a) i = (decide (a ≤ i) && bit y (i-a)) := by
  rw [show y * 2^a = (↑(y.val*2^a : ℕ) : Word n) by simp,bit_cast _ hi,
    Nat.testBit_mul_two_pow]; rfl

theorem depends (hn : 6 ≤ n) (a : ℕ) {y z : Word n}
    (h : ∀ i ∈ window hn a, atBit y i = atBit z i) : phase a y = phase a z := by
  apply congrArg χ
  apply bit_ext
  intro i
  change Fin 6 at i
  have hi : i.val + (n-6) < n := by omega
  have hh := h (index hn a i) (mem_image_of_mem _ (mem_univ i))
  rw [at_word,at_word,high,high,bit_cast _ i.isLt,bit_cast _ i.isLt,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
  change bit (y * 2^a) _ = bit (z * 2^a) _
  rw [bit_product a y hi,bit_product a z hi]
  exact congrArg (fun t => decide (a ≤ i.val + (n-6)) && t) hh

/-- Subtracting a power of two fills every bit at and above its position. -/
theorem output_bit (a : ℕ) (ha : a ≤ n) (i : Fin n) :
    atBit (-((2:Word n)^a)) i = decide (a ≤ i.val) := by
  have hx : -((2:Word n)^a) = (↑((2^(n-a)-1)*2^a : ℕ) : Word n) := by
    rw [Nat.sub_mul,← pow_add,Nat.sub_add_cancel ha,one_mul,
      Nat.cast_sub (Nat.pow_le_pow_right (by decide) ha)]
    have hz : (↑(2^n : ℕ) : Word n) = 0 := ZMod.natCast_self _
    rw [hz,zero_sub,Nat.cast_pow,Nat.cast_ofNat]
  rw [hx,at_word,bit_cast _ i.isLt,Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp; omega

end HexagonV2.Inputs
