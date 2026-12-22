import UnitaryQFT.Digits.Verified

/-! Expand each factor in the inverse series into its signed binary digits. The first k entries are coefficients and all remaining entries are copies of the argument. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Reciprocal

open Digits Inverse Calibration Recenter
open scoped Classical
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

structure Valid (t : Digits.Data) (s p : ℕ) : Prop where
  levels : s ≤ p
  width : t.rows.fractional < 2^p
  table : ∀ j < 2^s, ‖t.rows.entry j‖ ≤ 1/4
  short : ‖t.arg.val (2^p)‖ ≤ 1/4

theorem valid {f : Poly s} (h : Recenter.Implements t.rows t.arg f d p) (hs : s ≤ p) :
    Valid t s p := ⟨hs,h.length,h.table,h.short⟩

abbrev Choices (k p : ℕ) := Fin k → Word p
abbrev Positions (n p : ℕ) := Fin n → Digit p

def total (j : Choices k p) := ∑ i, (j i).val
def used (j : Choices k p) := k + total j

def index (j : Choices k p) (i : ℕ) : Word p :=
  if h : i < k then j ⟨i,h⟩ else 0

def arg (j : Choices k p) (i : ℕ) (u : Digit p) : Cell p :=
  (decide (i < k),index j i,u)

noncomputable def coeff (t : Digits.Data) (s : ℕ) (j : ℕ) :=
  if j < 2^s then t.rows.entry j else 0

noncomputable def atom (t : Digits.Data) (s : ℕ) (j : Choices k p) (i : ℕ) (u : Digit p) : ℂ :=
  if target t s (arg j i u) then Complex.I^(exponent u.1)/2^(u.2.val+1) else 0

theorem atom_sum (h : Valid t s p) (j : Choices k p) (i : ℕ) :
    ∑ u, atom t s j i u =
      if hi : i < k then coeff t s (j ⟨i,hi⟩).val else t.arg.val (2^p) := by
  by_cases hi : i < k
  · by_cases hv : (j ⟨i,hi⟩).val < 2^s
    · simpa [atom,target,intended,arg,index,hi,hv,coeff,Digits.contribution,Recenter.Block.entry] using
        signed (h.table _ hv) h.width.le
    · simp [atom,target,arg,index,hi,hv,coeff]
  · simpa [atom,target,intended,arg,hi,Digits.contribution] using
      signed (p:=p) h.short (le_refl _)

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
