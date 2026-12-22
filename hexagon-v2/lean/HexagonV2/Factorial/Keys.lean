import UnitaryQFT.Lottery.Distribution
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Strictly increasing uniform keys

The successful samples are in bijection with subsets of the key space.
The argument works for arbitrary key width, including the width used
in the text and the wider keys used below to pay for extra fields.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

/-- Probability of the strict order test on independent uniform keys. -/
def keyProb (m j : ℕ) : ℂ :=
  avg fun z : Fin j → Word m => if StrictMono (fun i => (z i).val) then 1 else 0

def keys (p j : ℕ) : ℂ := keyProb (5*p) j

private theorem count_keys (m j : ℕ) :
    #{z : Fin j → Word m | StrictMono (fun i => (z i).val)} = (2^m).choose j := by
  conv_rhs => rw [← card_range (2^m), ← card_powersetCard]
  refine card_bij (fun z _ => univ.image (fun i => (z i).val)) ?_ ?_ ?_
  · intro z hz
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (ZMod.val_lt (z i))
    · rw [card_image_of_injective _ (mem_filter.mp hz).2.injective, card_univ, Fintype.card_fin]
  · intro z hz w hw h
    dsimp only at h
    let s := univ.image (fun i => (z i).val)
    have hc : #s = j := by
      unfold s
      rw [card_image_of_injective _ (mem_filter.mp hz).2.injective, card_univ, Fintype.card_fin]
    have ez := orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ i))
      (mem_filter.mp hz).2
    have ew := orderEmbOfFin_unique hc (fun i => by
      unfold s
      rw [h]
      exact mem_image_of_mem _ (mem_univ i)) (mem_filter.mp hw).2
    exact funext fun i => ZMod.val_injective _ (congrFun (ez.trans ew.symm) i)
  · intro s hs
    obtain ⟨hb, hc⟩ := mem_powersetCard.mp hs
    let z : Fin j → Word m := fun i => s.orderEmbOfFin hc i
    have hv : (fun i => (z i).val) = s.orderEmbOfFin hc := by
      funext i
      exact ZMod.val_natCast_of_lt (mem_range.mp (hb (s.orderEmbOfFin_mem hc i)))
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [hv]
      exact (s.orderEmbOfFin hc).strictMono
    · dsimp only
      rw [hv, image_orderEmbOfFin_univ]

theorem keyProb_eq (m j : ℕ) :
    keyProb m j = (↑((2^m).choose j) : ℂ) / (2^m)^j := by
  rw [keyProb, avg, sum_boole, count_keys]
  simp [Word, ZMod.card]

theorem keyProb_le (m j : ℕ) : ‖keyProb m j‖ ≤ 1 := by
  rw [keyProb_eq, norm_div, Complex.norm_natCast, norm_pow, norm_pow]
  norm_num
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_pow (2^m) j

private theorem falling (hj : j ≤ 2^m) :
    (∏ i : Fin j, (1 - (i.val : ℂ) / 2^m)) =
    (↑((2^m).descFactorial j) : ℂ) / (2^m)^j := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Fin.prod_univ_eq_prod_range
    (fun i => 1 - (i : ℂ) / 2^m)]
  calc
    _ = ∏ i ∈ range j, ((↑(2^m - i : ℕ) : ℂ) / 2^m) := by
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub ((mem_range.mp hi).le.trans hj), Nat.cast_pow, Nat.cast_ofNat,
        sub_div, div_self (by exact pow_ne_zero m (by norm_num))]
    _ = _ := by rw [prod_div_distrib, prod_const, card_range]

/-- The order test followed by the reciprocal correction gives the exact factorial. -/
theorem factorial (hj : j ≤ 2^m) :
    keyProb m j * (∏ i : Fin j, (1 - (i.val : ℂ) / 2^m)⁻¹) =
      1 / (↑j.factorial : ℂ) := by
  have hc : (↑((2^m).choose j) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hf : (↑j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [keyProb_eq, prod_inv_distrib, falling hj,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

end HexagonV2.Factorial
