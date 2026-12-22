import UnitaryQFT.Sandwich.Emit

/-! The generator uses only the input width and fixed settings. The guard avoids partial operations on small or nondyadic inputs. The outer algorithm never calls it outside the proved range. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

open Payment
variable {c₀ : Compact.Machine} {N : ℕ}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

open Filter Outer
open Dyadic (wordWidth pairIndex)
open Correction (tol)
variable {u : Layer.Settings}

structure Family where
  config : Layer.Settings
  threshold : ℕ
  supported : ∀ p ≥ threshold, Valid config p

theorem family : Nonempty Family := by
  obtain ⟨a⟩ := Layer.settings
  obtain ⟨n,h⟩ := eventually_atTop.1 (valid a)
  exact ⟨⟨a,n,h⟩⟩

namespace Family
variable (t : Family)

def K := 2^t.threshold + divisor t.config
def G := cost t.config

theorem positive : 0 < t.K := Nat.add_pos_right _ (Sandwich.positive t.config)

def atWidth (N p : ℕ) : Listing.Source N :=
  if hw : N = 2^p then
    if hp : t.threshold ≤ p then
      hw.symm ▸ emit (t.supported p hp)
    else ⟨0,[]⟩
  else ⟨0,[]⟩

def source (N : ℕ) := t.atWidth N (Nat.log 2 N)

theorem dyadic {p : ℕ} (hp : t.threshold ≤ p) :
    t.source (2^p) = emit (t.supported p hp) := by
  rw [source,Nat.log_pow (by decide : 1 < 2),atWidth,dif_pos rfl,dif_pos hp]

theorem raw : Amplifier.RawGenerator t.source t.K t.G := by
  rintro _ k ⟨p,rfl⟩ hs
  have ha := (Nat.le_mul_of_pos_right t.K (by omega : 0 < k+1)).trans hs
  have ht : t.threshold ≤ p := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge
      ((Nat.le_add_right _ (divisor t.config)).trans ha)
  have he : k ≤ 2^p/divisor t.config := by
    rw [Nat.le_div_iff_mul_le (Sandwich.positive t.config),mul_comm]
    exact (Nat.mul_le_mul (Nat.le_add_left _ (2^t.threshold)) (Nat.le_succ k)).trans hs
  rw [t.dyadic ht]
  obtain ⟨hw,hg,hc⟩ := emit_verified (t.supported p ht)
  exact ⟨hw,hg,hc.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he))⟩

def short (P : ℕ) := Amplifier.finish (t.source P)

theorem short_ok : Listing.ShortGenerator t.short (7*t.K) (Amplifier.factorG t.G) :=
  t.raw.shorten t.positive

end Family

end Sandwich

end UnitaryQFT.Preprocessing.Wired
