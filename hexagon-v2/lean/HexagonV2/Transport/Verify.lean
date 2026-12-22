import HexagonV2.Transport.Script
import HexagonV2.Physical.Tables
import HexagonV2.Physical.Selection
import HexagonV2.Arithmetic.Test

/-!
# Deciding whether all charged bits match

Reduce the bit discrepancies to a single flag, keeping a copy of the
mask so its Hamming weight can be included in the coefficient.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open scoped Classical in
def certify (z : A × A × A) : Bool := decide (Fits z.1 z.2.1 z.2.2)

omit [Fintype A] [DecidableEq A] in
theorem certified (z : A × A × A) :
    certify z = true ↔ Fits z.1 z.2.1 z.2.2 := by simp [certify]

def fault (z : Bool × Bool × Bool) : Bool := z.1 && (z.2.1 != z.2.2)

def faults (z : A × A × A) : Pos A → Bool := fun i =>
  fault (atBit z.1 i,atBit z.2.1 i,atBit z.2.2 i)

omit [Fintype A] [DecidableEq A] in
theorem no_fault (z : A × A × A) :
    faults z = zeros (Pos A → Bool) ↔ Fits z.1 z.2.1 z.2.2 := by
  simp [funext_iff,faults,fault,HexagonV2.Marks.Fits]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

def Certifier (c : ℕ) : Prop :=
  ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    Computes (certify (A:=A)) (c*(width A+1)) (c*(Nat.clog 2 (width A)+1))

theorem certifier : ∃ c, Certifier c := by
  obtain ⟨u,hu⟩ := Local.of_fun fault
  obtain ⟨v,hv⟩ := Arithmetic.threshold_cost
  refine ⟨u+v,fun A _ _ _ => ?_⟩
  have hw := ((bits_layout A).prod (((bits_layout A).prod (bits_layout A)).trans
    (split_layout _ _ _).symm)).trans (split_layout _ _ _).symm
  have hf : Computes (faults (A:=A)) (width A*u) u := (hu.rows (Pos A)).input hw
  have hh := hf.seq (Arithmetic.clear_cost hv (Pos A → Bool))
  rw [width_array,width_bool,mul_one] at hh
  change Computes _ (width A*u+v*(width A+1)) (u+v*(Nat.clog 2 (width A)+1)) at hh
  refine (hh.mono (by ring_nf; omega) (by ring_nf; omega)).change ?_
  intro z
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,no_fault,certified])

variable {X Y Z C M N Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg C] [Reg M] [Reg N] [Reg Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype C] [Fintype M] [Fintype N] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq C] [DecidableEq M] [DecidableEq N]
  [DecidableEq Q] {g₁ g₂ d₁ d₂ f₁ f₂ h₁ h₂ : ℕ}

namespace Script

def verified (P : Script X Y Q) (z : X × Q) : Y × Bool × Q :=
  let v := P.raw z.1 z.2
  (v.1,certify (v.2.1,v.2.2,z.2),v.2.1)

omit [Fintype X] [DecidableEq X] [Reg X] [Fintype Y] [DecidableEq Y] [Reg Y]
  [Fintype Q] [DecidableEq Q] in
theorem Answers.valid {P : Script X Y Q} {x : X} {y : Y} {a z : Q}
    (h : P.Answers x y a z) (v : Q) :
    (P.verified (x,v)).2.1 = true ↔ Fits a z v :=
  (certified _).trans (h v).1

omit [Fintype X] [DecidableEq X] [Reg X] [Fintype Y] [DecidableEq Y] [Reg Y]
  [Fintype Q] [DecidableEq Q] in
theorem Answers.correct {P : Script X Y Q} {x : X} {y : Y} {a z v : Q}
    (h : P.Answers x y a z) (hv : Fits a z v) :
    P.verified (x,v) = (y,true,a) := by
  have he := (h v).2 hv
  simp only [verified,he,(certified (a,z,v)).mpr hv]

theorem Cost.raw {P : Script X Y Q} (h : P.Cost g₁ f₁ d₁ h₁) :
    Computes (fun z : X × Q => P.raw z.1 z.2)
      (g₁ + 9*(width X + width Y)) (f₁+d₁+h₁+18) := by
  obtain ⟨l,m,n,e,a,b,c⟩ := h
  have hh := (((Computes.copy X).tensor a).seq b).seq ((Computes.copy Y).tensor c)
  exact hh.mono (by omega) (by omega)

theorem Cost.verified {P : Script X Y Q} (h : P.Cost g₁ f₁ d₁ h₁) (hc : Certifier c) :
    Computes P.verified
      (g₁ + 20*(width X+width Y) + (c+20)*(width Q+1))
      (f₁+d₁+h₁+45+c*(Nat.clog 2 (width Q)+1)) := by
  have p := h.raw.fork ((Computes.copy Q).onSecond X)
  have ha := (Computes.copy Y).onFirst ((Q × Q) × Q)
  have hb := ((hc Q).input (Wiring.assoc Q Q Q)).onSecond Y
  have hd := (((Computes.copy Q).onFirst Q).onFirst Q).onSecond Y
  have hh := p.seq ((ha.fork (hb.fork hd)).input (Wiring.assoc Y (Q × Q) Q))
  exact hh.mono (by ring_nf; omega) (by omega)

end Script

end HexagonV2.Transport
