import UnitaryQFT.Words.Chain

/-! The number of subwords in a word is bounded independently of the input length. Thus we can absorb all errors into a single exponential estimate. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}

open Correction (tol)
variable {u : Layer.Settings}


open Filter

def limit (u : Layer.Settings) := Wide.blocks u.widthConstant
def steps (u : Layer.Settings) (p : ℕ) := Dyadic.wordWidth p / shorter u p - 1
def cost (u : Layer.Settings) := limit u * price u
def divisor (u : Layer.Settings) := 2*denom u

theorem positive (u : Layer.Settings) : 0 < divisor u := by
  have hh := u.positive
  unfold divisor denom
  omega

structure Ready (u : Layer.Settings) (p : ℕ) : Prop where
  start : u.start ≤ p
  wide : Wide.Ready u.product p
  full : amount (shorter u p) (steps u p) = Dyadic.wordWidth p
  fits : steps u p + 1 ≤ limit u
  error : (limit u:ℝ) * (2*tol (denom u) p) ≤ tol (divisor u) p

theorem ready (u : Layer.Settings) : ∀ᶠ p in atTop, Ready u p := by
  have hd : 0 < denom u := by unfold denom; have := u.positive;omega
  filter_upwards [eventually_ge_atTop u.start, Wide.ready u.product,
    Correction.absorb (denom u) (limit u*2) 0 hd] with p hp hf he
  have hw := hf.width_ok
  have hs : 0 < shorter u p := by
    unfold shorter Layer.Settings.widthConstant
    rw [hw.halves]
    have := hw.many
    omega
  have hq : 0 < Dyadic.wordWidth p := by have := word_bound p;omega
  have heq : amount (shorter u p) (steps u p) = Dyadic.wordWidth p := by
    have hu := Nat.mul_div_cancel' hw.divides
    change shorter u p * (Dyadic.wordWidth p / shorter u p) = _ at hu
    have hl : 0 < Dyadic.wordWidth p / shorter u p :=
      Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hu;omega)
    rw [amount_eq, steps, Nat.sub_add_cancel hl,hu]
  refine ⟨hp,hf,heq,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hs
    rw [←amount_eq,heq]
    have hh : Dyadic.wordWidth p ≤ Wide.width p := by unfold Wide.width;omega
    refine hh.trans (hw.bound.trans (Nat.mul_le_mul_right _ ?_))
    change Wide.chunk u.product.outer.C p ≤ side u.product.outer.C p
    rw [hw.halves]
    omega
  · rw [pow_zero,mul_one] at he
    have hk : (limit u:ℝ)*2 ≤ (2:ℝ)^(limit u*2) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=limit u*2)).le
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hk (Correction.pos _ _).le).trans he

def byWidth (h : a = b) (c : Circuit (Rows r a)) : Circuit (Rows r b) := h ▸ c

theorem byWidth_ok {c : Circuit (Rows r a)} (h : a = b) (hg : Size c g)
    (hu : Close c (copies r (qft a)) d) :
    Size (byWidth h c) g ∧ Close (byWidth h c) (copies r (qft b)) d := by
  subst b
  exact ⟨hg,hu⟩

def generate (f : Ready u p) : Circuit (Rows (count p) (Dyadic.wordWidth p)) :=
  byWidth f.full (chain f.wide f.start (steps u p))

theorem verified (f : Ready u p) :
    Size (generate f) (cost u*2^p) ∧
    Close (generate f) (copies (count p) (qft (Dyadic.wordWidth p))) (tol (divisor u) p) := by
  apply byWidth_ok
  · rw [cost,mul_assoc]
    exact (chain_size f.wide f.start f.full.le).mono (Nat.mul_le_mul_right _ f.fits)
  · refine (chain_ok f.wide f.start f.full.le).mono (le_trans ?_ f.error)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast f.fits)
      (mul_nonneg (by norm_num) (Correction.pos _ _).le)

end Words

end UnitaryQFT.Preprocessing.Wired
