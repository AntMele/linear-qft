import UnitaryQFT.Routing.Linear
import UnitaryQFT.Strips.Error

/-! The generated circuit implements a whole batch of small phases with linear size and exponentially small error. Its inputs are the widths and the constants of the construction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

open Wires
variable {c : Machine} {J r : ℕ}

open Filter
open Inner

noncomputable def target (h : ℕ) (x : Boxes m s t) :=
  ∏ i, χ (↑((x i).1.val*(x i).2.val) : Word (s+t+h))

theorem target_eq (h : ℕ) (x : Boxes m s t) :
    target h x = Strips.ideal (s+t) h (volumes x) := rfl

theorem unit (h : ℕ) (x : Boxes m s t) : ‖target h x‖ = 1 := by
  simp only [target,norm_prod,norm_χ,prod_const_one]

theorem volumes_le (x : Boxes m s t) (i : Fin m) : volumes x i ≤ 2^(s+t) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ZMod.val_lt _).le (ZMod.val_lt _).le

structure Margin (p : ℕ) : Prop where
  accurate : ∀ {k h b d m : ℕ}, Ready p k h b d → m ≤ 2^p →
    ∀ x : Fin m → ℕ, (∀ i, x i ≤ 2^k) →
      ‖clipped p k h b d x - Strips.ideal k h x‖ ≤ Correction.tol 2 p
  slack : 15*Correction.tol 2 p ≤ Correction.tol 4 p

theorem margins : ∀ᶠ p in atTop, Margin p := by
  filter_upwards [Strips.uniform,Correction.absorb 2 4 0 (by decide)] with p ha h
  refine ⟨ha,?_⟩
  have := Correction.pos 2 p
  norm_num at h
  linarith

def build (f : Fits c J m p s t) (q : Ready p (s+t) h b d) (hd : d ≤ J) (hb : 2 ≤ b) :
    Circuit (Boxes m s t) :=
  ((halfway f q hd hb).amp (gridPins m s t)).circuit

theorem verified (f : Fits c J m p s t) (q : Ready p (s+t) h b d)
    (hd : d ≤ J) (hb : 2 ≤ b) (hp : Margin p) :
    Size (build f q hd hb) (factor c J d * 2^p) ∧
    Approx (build f q hd hb) (target h) (Correction.tol 4 p) := by
  let a := halfway f q hd hb
  let e := gridPins m s t
  refine ⟨(a.amp e).cost.mono (f.linear d),_,(a.amp e).works,fun x => ?_⟩
  have hn : ‖clipped p (s+t) h b d (volumes x)/2‖ ≤ 1 := by
    simpa using entry_small a.works e x x
  refine (poly_close hn (unit h x) ?_).trans hp.slack
  rw [target_eq,←sub_div,norm_div,Complex.norm_ofNat]
  have hi := hp.accurate q f.rows (volumes x) (volumes_le x)
  have := Correction.pos 2 p
  linarith

theorem available (c : Machine) (hJ : 0 < J) :
    ∀ᶠ p in atTop, Margin p ∧ ∀ {m s t : ℕ}, s+t < p → m ≤ 2^p →
      m*3 ≤ J*Select.slots p → Fits c J m p s t := by
  filter_upwards [sufficient c hJ,margins] with p hf ha
  exact ⟨ha,fun hg hm hn => ⟨hJ,hg,hm,hn,hf.2,hf.1⟩⟩

end Routing

end UnitaryQFT.Preprocessing.Wired
