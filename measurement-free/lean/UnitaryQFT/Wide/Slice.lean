import UnitaryQFT.Wide.Split
import UnitaryQFT.Wide.Approx

/-! Read each piece directly from the input. Shifting the piece on the way into a register changes its phase denominator at no additional arithmetic cost. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}


noncomputable def pieceAt (a h i r : ℕ) (x : Word w) : Word a :=
  ↑((part h x.val i).val * 2^r : ℕ)

def pins (w a h i r : ℕ) : Read (Word w) (Word a) := fun j =>
  if r ≤ j.val ∧ j.val-r < h then address w (j.val-r+h*i) else .inl false

theorem reads (w a h i r : ℕ) : Reads (pins w a h i r) (pieceAt a h i r) := by
  intro x j
  change Fin a at j
  rw [at_word,pieceAt,bit_cast _ j.isLt,Nat.testBit_mul_two_pow,part_val,wordDigit,←pow_mul,
    Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hv : r ≤ j.val ∧ j.val-r < h
  · simpa only [pins,if_pos hv,decide_eq_true hv.1,decide_eq_true hv.2,Bool.true_and] using
      address_read x (j.val-r+h*i)
  · rw [pins,if_neg hv]
    by_cases hd : r ≤ j.val
    · have h₀ : ¬ j.val-r < h := fun h₁ => hv ⟨hd,h₁⟩
      simp [h₀]
    · simp [hd]

theorem reads_part (w h i : ℕ) :
    Reads (pins w h h i 0) (fun x : Word w => part h x.val i) := by
  have he : (fun x : Word w => part h x.val i) = pieceAt h h i 0 := by
    funext x
    simp only [pieceAt,pow_zero,mul_one,ZMod.natCast_zmod_val]
  rw [he]
  exact reads _ _ _ _ _

noncomputable def major (a h i j : ℕ) (z : Pairs m w) : Pairs m a :=
  (fun l => pieceAt a h i (a-places w h i j) (z.1 l),
   fun l => pieceAt a h j 0 (z.2 l))

def majorPins (m w a h i j : ℕ) : Read (Pairs m w) (Pairs m a) :=
  Sum.elim (fun x => Sum.map id (fun u => Sum.inl (x.1,u))
    (pins w a h i (a-places w h i j) x.2))
    (fun x => Sum.map id (fun u => Sum.inr (x.1,u)) (pins w a h j 0 x.2))

theorem major_read (m w a h i j : ℕ) :
    Reads (majorPins m w a h i j) (major a h i j) := by
  intro z l
  rcases l with ⟨l,r⟩|⟨l,r⟩
  · change atBit (pieceAt a h i _ (z.1 l)) r = _
    rw [reads w a h i (a-places w h i j) _ _]
    simp only [majorPins,Sum.elim_inl]
    cases pins w a h i (a-places w h i j) r <;> rfl
  · change atBit (pieceAt a h j 0 (z.2 l)) r = _
    rw [reads w a h j 0 _ _]
    simp only [majorPins,Sum.elim_inr]
    cases pins w a h j 0 r <;> rfl

theorem major_eq (ha : places w h i j ≤ a) (z : Pairs m w) :
    Batch.ideal (major a h i j z) = portion h i j z := by
  unfold Batch.ideal dotProduct major portion piecePhase
  rw [χ_sum]
  refine prod_congr rfl fun l _ => ?_
  dsimp only [pieceAt]
  rw [pow_zero,mul_one,←Nat.cast_mul,←χ_scaled ha,scaled,
    ←Nat.cast_ofNat (R:=Word a) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
  congr 2
  ring

end Wide

end UnitaryQFT.Preprocessing.Wired
