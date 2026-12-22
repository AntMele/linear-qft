import UnitaryQFT.Retain.Generate
import UnitaryQFT.Inverse.Normalize

/-! A displacement of magnitude d crosses a boundary on precisely min(d,L) of the L low words. The count is unchanged if we reverse the displacement. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


theorem low_test {x L M : ℕ} (hL : 0 < L) (hx : x < M)
    (hc : L * (x/L+1) ≤ M) (hd : d+L ≤ M) :
    x/L = (x+d)%M/L ↔ x%L+d < L := by
  have he := Nat.div_add_mod x L
  have hb := Nat.mod_lt x hL
  have hj : L*(x/L+1) = L*(x/L)+L := by ring
  by_cases hu : x+d < M
  · rw [Nat.mod_eq_of_lt hu]
    refine ⟨fun h => ?_,fun h => (Nat.div_eq_of_lt_le ?_ ?_).symm⟩
    · have hh := Nat.lt_mul_div_succ (x+d) hL
      rw [← h] at hh
      omega
    · rw [mul_comm];omega
    · rw [mul_comm];omega
  · have hm : (x+d)%M = x+d-M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ x+d),Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have hn : (x+d-M)/L < x/L := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm];omega)
    omega

theorem mismatch_eq (even : q/2+q/2 = q) (hl : 2 ≤ q) (u : Word q)
    (hd : 2*d ≤ 2^q) :
    mismatch u (u+d) = if u.val%2^(q/2)+d < 2^(q/2) then 0 else 1 := by
  have ht := ZMod.val_lt u
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show q/2+1 ≤ q by omega)
  rw [pow_succ] at hn
  have hb := high_lt even u
  have he : 2^(q/2)*(u.val/2^(q/2)+1) ≤ 2^q :=
    (Nat.mul_le_mul_left _ (show u.val/2^(q/2)+1 ≤ 2^(q/2) from hb)).trans_eq
      (by rw [←pow_add,even])
  have hm : 0 < 2^q := by positivity
  simp only [mismatch,high,high,ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : d < 2^q),
    low_test (by positivity) ht he (by omega : d+2^(q/2) ≤ 2^q)]

theorem count_low (l d : ℕ) :
    (∑ i : Word l, if i.val+d < 2^l then (0:ℝ) else 1) = min d (2^l) := by
  rw [sum_word_range]
  have h : (∑ j ∈ range (2^l), if (j:Word l).val + d < 2^l then (0:ℝ) else 1) =
      ∑ j ∈ range (2^l), if j+d < 2^l then 0 else 1 := by
    refine sum_congr rfl fun j hj => ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
  have hp := sum_range_add (fun j => if j+d < 2^l then (0:ℝ) else 1)
    (2^l-d) (min d (2^l))
  rw [show 2^l-d+min d (2^l) = 2^l by omega] at hp
  rw [h,hp,sum_eq_zero (by intro i hi;have := mem_range.mp hi;rw [if_pos (by omega)]),zero_add]
  refine Eq.trans (sum_congr rfl (g:=fun _ => (1:ℝ)) ?_) (by simp)
  intro i _
  rw [if_neg (by omega)]

theorem count_halves (l d : ℕ) :
    (∑ u : Word (l+l), if u.val%2^l+d < 2^l then (0:ℝ) else 1) =
      2^l * (min d (2^l):ℕ) := by
  rw [←Equiv.sum_comp (joinEquiv l l),Fintype.sum_prod_type]
  simp only [join_apply,join_val,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (ZMod.val_lt _),
    count_low,sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem crossings (even : q/2+q/2 = q) (hl : 2 ≤ q) (hd : 2*d ≤ 2^q) :
    (∑ u : Word q, mismatch u (u+d)) = 2^(q/2) * (min d (2^(q/2)):ℕ) := by
  simp_rw [mismatch_eq even hl _ hd]
  have h := count_halves (q/2) d
  rwa [even] at h

theorem flip (q d : ℕ) :
    (∑ u : Word q, mismatch u (u-(d:Word q))) = ∑ u : Word q, mismatch u (u+d) := by
  refine Fintype.sum_equiv (Equiv.subRight (d:Word q)) _ _ (fun u => ?_)
  simp [mismatch,eq_comm]

end Crossing

end UnitaryQFT.Preprocessing.Wired
