import UnitaryQFT.Words.Combine

/-! Fit unequal registers into the full product circuit by shifting the first argument. The extra low zeroes cancel the larger denominator. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}


open Wide (pieceAt pins)

noncomputable def embed (w : ℕ) (z : Pair r a b) : Wide.Pairs r w :=
  (fun i => pieceAt w a 0 (w-(a+b)) (z i).1,fun i => pieceAt w b 0 0 (z i).2)

def embedPins (r a b w : ℕ) : Read (Pair r a b) (Wide.Pairs r w) :=
  Sum.elim (fun x => Sum.map id (fun j => (x.1,Sum.inl j)) (pins a w a 0 (w-(a+b)) x.2))
    (fun x => Sum.map id (fun j => (x.1,Sum.inr j)) (pins b w b 0 0 x.2))

theorem embed_read (r a b w : ℕ) : Reads (embedPins r a b w) (embed w) := by
  intro z l
  rcases l with ⟨i,j⟩|⟨i,j⟩
  · change atBit (pieceAt w a 0 _ (z i).1) j = _
    rw [Wide.reads a w a 0 (w-(a+b)) _ _]
    simp only [embedPins,Sum.elim_inl]
    cases pins a w a 0 (w-(a+b)) j <;> rfl
  · change atBit (pieceAt w b 0 _ (z i).2) j = _
    rw [Wide.reads b w b 0 0 _ _]
    simp only [embedPins,Sum.elim_inr]
    cases pins b w b 0 0 j <;> rfl

theorem scalar (hw : a+b ≤ w) (x : Word a) (y : Word b) :
    χ (pieceAt w a 0 (w-(a+b)) x * pieceAt w b 0 0 y) = Blocks.full x y := by
  have he : Blocks.full x y = χ (↑(x.val*y.val) : Word (a+b)) := by
    rw [χ_nat,Blocks.full,Nat.cast_mul]
  simp only [pieceAt,part_val,wordDigit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (ZMod.val_lt x),
    Nat.mod_eq_of_lt (ZMod.val_lt y),mul_one]
  rw [←Nat.cast_mul,he,←χ_scaled hw,scaled,
    ←Nat.cast_ofNat (R:=Word w) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
  congr 2
  ring

theorem embedded (hw : a+b ≤ w) :
    diagonal (fun z : Pair r a b => Batch.ideal (embed w z)) = copies r (phase a b) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, parallel, phase, Batch.ideal_product, embed,scalar hw,Function.uncurry]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [diagonal_apply,if_neg h]
  exact (prod_eq_zero (mem_univ i)
    (by rw [phase, diagonal_apply,if_neg hi] : phase a b (x i) (y i) = 0)
    (f:=fun j => phase a b (x j) (y j))).symm

variable {u : Correction.Settings}

def couple (f : Wide.Ready u p) (a b : ℕ) :=
  Wide.Net.pull (Wide.generate f) (Wide.batchPins (count p) (Wide.width p))
    (embedPins (count p) a b (Wide.width p)) (embed_read _ _ _ _)

theorem couple_ok (f : Wide.Ready u p) (hw : a+b ≤ Wide.width p) :
    Close (couple f a b).circuit (copies (count p) (phase a b))
      (Correction.tol (Wide.divisor u) p) := by
  rw [←embedded hw]
  exact of_diagonal (couple f a b).works

theorem couple_size (f : Wide.Ready u p) (a b : ℕ) :
    Size (couple f a b).circuit ((Wide.cost u+196)*2^p) := by
  refine (couple f a b).cost.mono ?_
  simp only [Index.fin, Wide.width, ← Outer.packed f.width_ok.large]
  exact le_of_eq (by ring)

end Words

end UnitaryQFT.Preprocessing.Wired
