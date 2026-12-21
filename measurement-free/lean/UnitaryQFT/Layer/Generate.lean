import UnitaryQFT.Layer.Build

/-! A uniform batch of subword Fourier transforms, with every gate determined by the input width and fixed constants. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

open Calibration BitPlans BitPlans.Code
variable {m j : ℕ} {u : Cuts}


open Outer (count)
variable {C : ℕ} {L : Lists (side C p)} {R : Recenter.Output (side C p)}

variable {M : Compact.Machine} {v : Circuit (Outer.Domain C p)}


open Filter
open Correction (tol)
structure Settings where
  product : Correction.Settings
  start : ℕ
  ok : product.start ≤ start
  slack : ∀ p ≥ start,
    (2:ℝ)^11 * (2^p)^1 * tol product.divisor p ≤ tol (2*product.divisor) p

theorem settings : Nonempty Settings := by
  obtain ⟨a⟩ := Correction.settings
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Correction.absorb a.divisor 11 1 a.positive)
  exact ⟨⟨a,a.start+n,by omega,fun _ hp => hn _ (by omega)⟩⟩

namespace Settings
variable (t : Settings)

def widthConstant := t.product.outer.C
def scale := gates t.product.machine t.widthConstant t.product.factor
def divisor := 2*t.product.divisor

theorem positive : 0 < t.divisor := Nat.mul_pos (by decide) t.product.positive

def run (p : ℕ) (hp : t.start ≤ p) : Circuit (Inputs t.widthConstant p) :=
  let u := (t.product.outer.inputs p).out
  build (t.product.valid p (t.ok.trans hp)) (t.product.run p (t.ok.trans hp)) u.circuits u.output

theorem verified (hp : t.start ≤ p) :
    Size (t.run p hp) (t.scale*2^p) ∧
    Close (t.run p hp) (copies (count p) (qft (side t.widthConstant p))) (tol t.divisor p) := by
  have hh := t.ok.trans hp
  have hr := t.product.outer.fits p (t.product.ok.trans hh)
  have hc := t.product.valid p hh
  obtain ⟨hg,he⟩ := t.product.verified hh
  obtain ⟨_,hl,ht,_⟩ := t.product.outer.generated (t.product.ok.trans hh)
  refine ⟨size hc hg hl hr.large _,(close hc (of_diagonal he) hl ht hr.large).mono ?_⟩
  apply le_trans _ (t.slack p hp)
  have hb := Correction.tail t.product.divisor (by have := hr.large;omega) (Outer.count_le hr.large)
  have hz : (0:ℝ) ≤ (12*(count p:ℝ)+Select.slots p+1)/2^(2^p)+2/2^(2^p) := by positivity
  norm_num only [show (2:ℝ)^11 = 2048 by norm_num,show (2:ℝ)^9 = 512 by norm_num] at hb ⊢
  linarith

end Settings

end Layer

end UnitaryQFT.Preprocessing.Wired
