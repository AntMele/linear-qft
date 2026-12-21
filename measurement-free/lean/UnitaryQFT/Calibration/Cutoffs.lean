import UnitaryQFT.Calibration.Algebra

/-! The three integers below are used twice, once in the physical
phase selector and once in the polynomial for the final correction. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}

open LinearQFT.Circuit

structure Cuts where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Cuts

variable {u : Cuts}
def Valid (u : Cuts) (m : ℕ) := u.a ≤ u.b ∧ u.b ≤ u.c ∧ u.c ≤ 2^m
def re (u : Cuts) : ℤ := 2*u.a-u.b
def im (u : Cuts) (m : ℕ) : ℤ := 2*u.c-u.b-2^m

def poly (s m : ℕ) (u : Cuts) : Poly s :=
  linear 1 1 (point 0 u.re) (point (idx 0 0 2) (u.im m))

noncomputable def val (u : Cuts) (m : ℕ) : ℂ :=
  meanPhase (fourPhase (2^m) u.a u.b u.c)

theorem Valid.value (h : u.Valid m) :
    u.val m = (u.re+(u.im m : ℂ)*Complex.I)/2^m := by
  rw [val,fourPhase_mean h.1 h.2.1 h.2.2,re,im]
  push_cast
  ring

theorem Valid.eval (h : u.Valid m) (hs : 3 ≤ s) :
    Calibration.eval (u.poly s m) m = u.val m := by
  have he : χ (idx (s:=s) 0 0 2) = Complex.I := by
    simpa [Coeff.square] using idx_phase hs 0 0 2
  rw [poly,linear_eval,point_eval,point_eval,he,h.value]
  simp [add_div]

theorem Valid.bound (h : u.Valid m) : |u.re| + |u.im m| ≤ (2:ℤ)^m := by
  obtain ⟨ha,hb,hc⟩ := h
  have ht : (u.c:ℤ) ≤ 2^m := by exact_mod_cast hc
  rw [re,im]
  have hr : |2*(u.a:ℤ)-u.b| ≤ u.b := abs_le.mpr ⟨by omega,by omega⟩
  have hi : |2*(u.c:ℤ)-u.b-2^m| ≤ 2^m-u.b := abs_le.mpr ⟨by omega,by omega⟩
  omega

theorem Valid.size (h : u.Valid m) (s : ℕ) : Calibration.size (u.poly s m) ≤ 2^m := by
  refine (linear_size ..).trans ?_
  simpa only [point_size,abs_one,one_mul] using h.bound

theorem Valid.circuit (h : u.Valid m) :
    ∃ V : Sq (Word m), Gates 3 V (302*(m+1)) (m+3) ∧ V 0 0 = u.val m :=
  meanPhase_cost _ (fourPhase_cost h.1 h.2.1 h.2.2)

theorem Valid.rescale (h : u.Valid m) {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {X : Sq A} (hx : Compiles X k) :
    Compiles (u.val m • X) (302*(m+1)+k) := by
  obtain ⟨H,hH,hh⟩ := h.circuit
  obtain ⟨w,hw,U,hU,rfl⟩ := hx
  obtain ⟨V,hV,e⟩ := rescale_by_register hU hH
  rw [hh] at e
  exact ⟨_,by omega,V,hV.mono le_rfl (by omega),e⟩

end Cuts

end UnitaryQFT.Preprocessing.Calibration
