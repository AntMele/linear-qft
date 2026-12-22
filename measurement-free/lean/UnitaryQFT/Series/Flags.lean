import UnitaryQFT.Series.Error

/-! The coefficient of degree k has phase i to the power k. We therefore need only its two low bits and a bit to reject the sample. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}


abbrev Flag := (Bool × Bool) × Bool

def flag (pass : Bool) (k : ℕ) : Flag :=
  ((!pass,decide (2 ≤ k%4)),decide (k%2 = 1))

noncomputable def flagAmp (v : Flag) : ℂ :=
  if v.1.1 then 0 else Encoding.sign v.1.2 * (if v.2 then Complex.I else 1)

theorem flag_eq (pass : Bool) (k : ℕ) :
    flagAmp (flag pass k) = if pass then Complex.I^k else 0 := by
  cases pass
  · simp [flagAmp,flag]
  · have he : Complex.I^k = Complex.I^(k%4) := by
      conv_lhs => arg 2; rw [←Nat.mod_add_div k 4]
      rw [pow_add,pow_mul,Complex.I_pow_four,one_pow,mul_one]
    rw [he]
    have hl : k%2 = k%4%2 := by omega
    unfold flag flagAmp
    rw [hl]
    generalize h : k%4 = z
    have hz : z < 4 := by omega
    interval_cases z <;> norm_num [Encoding.sign,Complex.I_sq,pow_succ]

def phaseI : Circuit Bool := literal (a:=0) boolOrder [.T 0,.T 0]

theorem phaseI_has : Has phaseI (diagonal fun x => if x then Complex.I else 1) := by
  convert literal_has (a:=0) boolOrder [.T 0,.T 0] using 1
  have he (i : Bool) : config boolOrder 0 i 0 = i :=
    (initial_holds boolOrder 0).read i ()
  have hi := (initial_holds boolOrder 0).injective
  ext i j
  rw [submatrix_apply,run,run_single,Gate.matrix,diagonal_mul_diagonal]
  have hh : χ (1 : Word 3) * χ (1 : Word 3) = Complex.I := by
    rw [←χ_add,show (1:Word 3)+1 = 2 by decide,Listing.Control.quarter]
  simp [diagonal_apply,he,hi.eq_iff]
  cases i <;> simp [hh]

def readFlag : Circuit Flag := Payloads.applyFlag phaseI

theorem readFlag_size : Size readFlag 515 :=
  Payloads.applyFlag_size ((literal_size (a:=0) boolOrder [.T 0,.T 0]).mono (by decide : 0+2 ≤ 2))

theorem readFlag_has : Has readFlag (diagonal flagAmp) :=
  Payloads.applyFlag_has phaseI_has

noncomputable def label (p : Parts A t) (v : A × Draw s t m) : Flag :=
  if v.2.1 then flag (decide (p.accepts v.1 m (v.2.2.1.val+1) v.2.2.2)) (v.2.2.1.val+1)
  else flag true 0

theorem label_eq (p : Parts A t) (v : A × Draw s t m) :
    flagAmp (label p v) = p.sample v.1 v.2 := by
  unfold label Parts.sample
  split
  · rw [flag_eq]; simp [hit,apply_ite Complex.ofReal,ite_mul]
  · simp [flag_eq]

end Series

end UnitaryQFT.Preprocessing.Wired
