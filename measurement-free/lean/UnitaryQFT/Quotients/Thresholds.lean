import UnitaryQFT.Quotients.Division
import UnitaryQFT.Tiles.Copies

/-! Compare against the quotient on 5p bits and the remainder on 2p bits. The extra threshold bit makes the comparison accept every sample when the denominator is one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


abbrev Entry (p : ℕ) := Word (5*p+1) × Word (2*p+1)
def pack (p : ℕ) := (Replicate.Codec.plain (5*p+1)).prod (Replicate.Codec.plain (2*p+1))

def entry (p j : ℕ) : Entry p :=
  let z := (row p j).out
  (↑z.1,↑z.2)

theorem entry_spec (hj : j < 2^p) :
    (j+1) * (entry p j).1.val + (entry p j).2.val = 2^(5*p) ∧
    (entry p j).1.val ≤ 2^(5*p) ∧ (entry p j).2.val < j+1 := by
  have hd : 0 < j+1 := by omega
  have hu := digits_spec hd (5*p) (5*p)
  have he := quotient_le hd (5*p) (5*p)
  have h1 := he.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have h2 := (hu.2.trans_le (show j+1 ≤ 2^p by omega)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ 2*p+1 by omega))
  simp only [entry,row,ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2]
  exact ⟨hu.1,he,hu.2⟩

noncomputable def portion (z : Word (b+1)) : ℂ := (↑(min z.val (2^b)) : ℂ)/2^b

theorem portion_eq (z : Word (b+1)) (h : z.val ≤ 2^b) :
    portion z = (z.val:ℂ)/2^b := by rw [portion,min_eq_left h]

theorem portion_le (z : Word (b+1)) : ‖portion z‖ ≤ 1 := by
  rw [portion,norm_div,Complex.norm_natCast,norm_pow,Complex.norm_ofNat]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right _ _)

noncomputable def ratioB (z : Entry p) : ℂ := portion z.2 / 2^(3*p)
noncomputable def approx (z : Entry p) : ℂ :=
  portion z.1 * ∑ i ∈ range (2^(p+5)), (ratioB z)^i

theorem ratio_le (hp : 1 ≤ p) (z : Entry p) : ‖ratioB z‖ ≤ 1/2 := by
  rw [ratioB,norm_div,norm_pow,Complex.norm_ofNat]
  exact div_le_div₀ (by norm_num) (portion_le _) (by norm_num) (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 3*p by omega))

theorem balance (hj : j < 2^p) :
    ((j:ℂ)+1) * portion (entry p j).1 = 1 - ratioB (entry p j) := by
  obtain ⟨hu,hq,hr⟩ := entry_spec hj
  have hs : (entry p j).2.val ≤ 2^(2*p) :=
    ((hr.trans_le (show j+1 ≤ 2^p by omega)).le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he : ((j:ℂ)+1) * (entry p j).1.val + (entry p j).2.val = 2^(5*p) := by exact_mod_cast hu
  rw [portion_eq _ hq,ratioB,portion_eq _ hs,div_div,←pow_add]
  rw [show 2*p+3*p = 5*p by omega]
  field_simp
  linear_combination he

end Quotients

end UnitaryQFT.Preprocessing.Wired
