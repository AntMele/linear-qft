import UnitaryQFT.Bootstrap.Work

/-! Compile the Fourier seed by overlapping small transforms. The only search is on O(log s) wires, and we certify the overlap of the actual list supplied to the calibration program. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Exact.Run
variable {s C : ℕ}

def make (C s : ℕ) : Charged (Source s) :=
  if h : 0 < s then
    let r := build (small C) 4 s 4 h
    ⟨⟨r.workBits,r.plain⟩, searchCost C (2*Listing.width 4 s 4) + overhead (small C) 4 s 4 h⟩
  else ⟨⟨0,[]⟩,0⟩

def Fits (D : ℕ) (u : Source s) : Prop :=
  s+u.workBits ≤ D*s ∧ u.gates.length ≤ D*s ∧
  9/10 ≤ ‖Twirl.overlap (Fourier.core (s:=s) (w:=u.workBits) (a:=0) u.gates)‖

theorem make_spec (hg : ShortGenerator (small C) 4 C) (hs : 0 < s) :
    Fits (1+5*Listing.budget 4 C) (make C s).out := by
  obtain ⟨hw,hl,_,h,_⟩ := hg.valid (by decide) hs (m:=4) le_rfl
  have he := (operator_error_iff _ _ (by positivity)).mpr h.joint
  change Acts _ (config (plainWires s) _) (config (plainWires s) _) (qft s) _ at he
  rw [←line_eq] at he
  have hh := deficit he
  have hb : bits s 4 ≤ 5*s := (bit_range hs 4).2.trans (by omega)
  have hc := hw.trans (Nat.mul_le_mul_left _ hb)
  have ht := hl.trans (Nat.mul_le_mul_left _ (show s+4 ≤ 5*s by omega))
  rw [←mul_assoc, mul_comm _ 5,mul_assoc] at hc ht
  rw [make,dif_pos hs]
  simp only [Fits,add_mul,one_mul,mul_assoc]
  refine ⟨by omega,by omega,le_trans ?_ (Complex.re_le_norm _)⟩
  unfold fidelity at hh
  linarith only [hh]

theorem short_width (hs : 0 < s) :
    1 ≤ 2*Listing.width 4 s 4 ∧ 2*Listing.width 4 s 4 ≤ 400*digits s := by
  obtain ⟨_,_,hl,hu⟩ := Listing.scale (by decide : 0 < 4) hs 4
  have he : bits s 4 = 4+digits s := rfl
  have := digits_pos hs
  omega

theorem make_cost (h : ShortGenerator (small C) 4 C) :
    ∃ L : ℕ, ∀ s ≥ 1, (make C s).cost ≤ 2^(L*s) := by
  obtain ⟨A,ha⟩ := poly_digits 2
  obtain ⟨T,ht⟩ := h.outer (by decide)
  let d := 37*(C+300)^2 * 400^2 * A
  refine ⟨d+(T+18)+1,fun s hs => ?_⟩
  have h₀ : searchCost C (2*Listing.width 4 s 4) ≤ 2^(d*s) := by
    obtain ⟨hz,hu⟩ := short_width hs
    apply (search_le C hz).trans
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ 37*(C+300)^2 * (400*digits s)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = 37*(C+300)^2 * 400^2 * (digits s)^2 := by ring
      _ ≤ _ := by unfold d;rw [mul_assoc _ A];exact Nat.mul_le_mul_left _ (ha s hs)
  have h₁ : overhead (small C) 4 s 4 hs ≤ 2^((T+18)*s) := by
    apply (ht s hs 4 (by decide)).trans
    have hu : s*digits s + 4*digits 4 ≤ 2^(2*s+16) := by
      have hh := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=s)).le
        ((digits_le s).trans Nat.lt_two_pow_self.le)
      rw [←pow_add,←two_mul] at hh
      rw [pow_add]
      have hv : 1 ≤ 2^(2*s) := Nat.one_le_pow _ _ (by decide)
      have := digits_le 4
      omega
    apply (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=T)).le hu).trans
    rw [←pow_add,add_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.le_mul_of_pos_right T hs;omega)
  simp only [make,dif_pos (show 0 < s from hs)]
  apply (Nat.add_le_add h₀ h₁).trans
  let e := (d+(T+18))*s
  have hd : d*s ≤ e := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hv : (T+18)*s ≤ e := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  apply (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    (Nat.pow_le_pow_right (by decide) hv)).trans
  rw [←mul_two,←pow_succ,add_mul _ 1,one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs e)

theorem fourier :
    ∃ C D L : ℕ, ∀ s ≥ 1, (make C s).cost ≤ 2^(L*s) ∧ Fits D (make C s).out := by
  obtain ⟨C,h⟩ := generator
  obtain ⟨L,hl⟩ := make_cost h
  exact ⟨C,1+5*Listing.budget 4 C,L,fun s hs => ⟨hl s hs,make_spec h hs⟩⟩

end UnitaryQFT.Preprocessing.Bootstrap
