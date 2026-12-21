import UnitaryQFT.Encoding.CompareUnary

/-!
A coherent implementation of the comparison factor in Appendix J,
starting with the two binary counts h and w. It uses no table lookup.
The circuit also works for superpositions of inputs with different
values of h and w.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Shifts

variable {M k : ℕ}

theorem difference_compute (k : ℕ) :
    Computes (fun z : Word k × Word k => z.1-z.2) (93*k+2) := by
  intro X _ _ _ p hp T _ _ _ F l h
  have hc := projected_copy (P := 3) (Projection.fst.comp hp)
  have ha := projected_add (P := 3) le_rfl (Projection.snd.comp hp)
  have hs : Reversible 3 (fun z : X × Word k => (z.1,z.2 - (p z.1).2))
      (45*k+1) (k+1) := ha.inverse (fun z => by simp)
  have hmid := h (X × Word k) Prod.fst Prod.snd Projection.fst Projection.snd
  have hfull := ((((hc.seq hs).left T).seq hmid).seq ((ha.seq hc).left T)).view
    (Wiring.swapLast _ _ _)
  refine (Reversible.clean (f := useOn (fun x => F x ((p x).1-(p x).2))) hfull ?_).mono ?_ ?_
  · rintro ⟨x,t⟩
    let a := xorSubset univ (zeros (Word k)) (p x).1
    change ((x,F x (a-(p x).2) t),xorSubset univ (a-(p x).2+(p x).2) (p x).1) = _
    simp only [a,xorSubset_zero,sub_add_cancel,xorSubset_again,useOn]
  · rw [width_word]; omega
  · rw [width_word]; omega

def countWidth (M : ℕ) := Nat.clog 2 (M+1)
abbrev Counts (M : ℕ) := Word (countWidth M) × Word (countWidth M)

theorem width_count (M : ℕ) :
    countWidth M ≤ M ∧ M < 2 ^ countWidth M ∧ 2 ^ countWidth M ≤ 2*(M+1) := by
  have hl (t : ℕ) : countWidth M ≤ t ↔ M + 1 ≤ 2 ^ t :=
    Nat.clog_le_iff_le_pow (by decide)
  refine ⟨(hl M).mpr Nat.lt_two_pow_self,(hl _).mp le_rfl,?_⟩
  cases h : countWidth M with
  | zero => simp; omega
  | succ t =>
    have hh : ¬ M+1 ≤ 2^t := fun ht => by have := (hl t).mpr ht; omega
    rw [pow_succ]
    omega

def countLength (M : ℕ) (x : Counts M) := thermometer M (x.1 - x.2).val

theorem countLength_compute (M : ℕ) :
    Computes (countLength M) (317*M+226) := by
  obtain ⟨h,_,hh⟩ := width_count M
  exact ((difference_compute (countWidth M)).seq (unary_compute M (countWidth M))).mono
    (by omega)

def countCompare (M : ℕ) := compareCoin (countLength M)
def countReject (M : ℕ) := multiplex (compareAt (countLength M))

theorem countReject_cost (M : ℕ) :
    Reversible 3 (fun z : (Counts M × Bool) × Word M =>
      ((z.1.1,z.1.2 ^^ decide (3 ≤ z.2.val % 2^(z.1.1.1-z.1.1.2).val)),z.2))
      (458*M+370) (458*M+370) := by
  refine ((comparison_gates (countLength_compute M)).mono (by omega : _ ≤ 458*M+370)
    (by omega : _ ≤ 458*M+370)).congr ?_
  ext ⟨⟨x,b⟩,r⟩ ⟨⟨y,d⟩,s⟩
  by_cases ht : r = s <;> simp [multiplex,compareAt,move,ht,countLength,reject3_thermometer]

theorem countCompare_cost (M : ℕ) :
    Gates 3 (countCompare M) (460*M+370) (458*M+370) :=
  (compareCoin_gates (countLength_compute M)).mono (by omega) (by omega)

theorem countCompare_alphabet (M : ℕ) :
    Alphabet (countCompare M) (9*(460*M+370)) (458*M+370) :=
  Alphabet.of_gates (countCompare_cost M)

def countBlock (M : ℕ) := zeroBlock
  (init (Counts M × Bool) (0 : Word M) * init (Counts M) false) (countCompare M)

theorem countBlock_exact (M : ℕ) :
    countBlock M = diagonal (fun x => coin (countLength M x)) :=
  coin_block (countLength M)

/-- The subtraction branch has prior weight 1/4 and the string has
weight 2^(-w). Their product with the comparison block is exactly
the coefficient required by the signed sum. -/
theorem countBlock_weight (x : Counts M) (hw : x.2.val + 2 ≤ x.1.val)
    (hm : x.1.val-x.2.val ≤ M) :
    (1/4:ℂ) * (1/2^x.2.val) * countBlock M x x = 3/4 * (1/2^x.1.val) := by
  rw [countBlock_exact,diagonal_apply_eq,countLength,ZMod.val_sub (by omega)]
  exact subtraction_coin hw hm

theorem countBlock_compiles (M : ℕ) : Compiles (countBlock M) (460*M+370) := by
  rw [countBlock_exact]
  exact (coin_compiles (countLength_compute M)).mono (by omega)

end UnitaryQFT.Encoding
