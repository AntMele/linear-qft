import UnitaryQFT.Encoding.Mask
import UnitaryQFT.Circuit.Alphabet

/-!
# The coherent prefix comparison in Appendix J

The prefix length may be in superposition. We read its thermometer bits
directly, mask the random word, and use the carry bit of a single addition
to compare against a constant. We uncompute the addition and the mask,
leaving the result XORed into the rejection flag.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset

variable {M : ℕ}

def thermometer (M d : ℕ) : Bits M := fun i => decide (i.val < d)

def maskedWord (u : Bits M) (x : Word M) : Word M :=
  (bitsEquiv M).symm fun i => u i && bit x i

theorem maskedWord_bit (u : Bits M) (x : Word M) (i : Fin M) :
    bit (maskedWord u x) i = (u i && bit x i) :=
  congrFun ((bitsEquiv M).apply_symm_apply _) i

theorem maskedWord_thermometer (d : ℕ) (x : Word M) :
    (maskedWord (thermometer M d) x).val = x.val % 2^d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < M
  · exact maskedWord_bit _ _ ⟨i,hi⟩
  · have hm := Nat.le_of_not_gt hi
    change bit _ i = (_ && bit x i)
    simp only [bit_high _ hm,Bool.and_false]

def reject3 (u : Bits M) (x : Word M) := decide (3 ≤ (maskedWord u x).val)

theorem reject3_thermometer (d : ℕ) (x : Word M) :
    reject3 (thermometer M d) x = decide (3 ≤ x.val % 2^d) := by
  rw [reject3,maskedWord_thermometer]

/-- Comparison with an arbitrary constant at most 2^M. -/
theorem threshold_bit (x : Word M) {a : ℕ} (ha : a ≤ 2^M) :
    bit ((x.val : Word (M+1)) + ((2^M-a : ℕ) : Word (M+1))) M =
      decide (a ≤ x.val) := by
  rw [← Nat.cast_add, bit_cast _ (Nat.lt_succ_self M)]
  by_cases h : a ≤ x.val
  · have hh : x.val + (2^M-a) = 2^M + (x.val - a) := by omega
    rw [hh,Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow
      ((Nat.sub_le x.val a).trans_lt (ZMod.val_lt x)), decide_eq_true h]
    rfl
  · rw [Nat.testBit_lt_two_pow (by omega),decide_eq_false h]

variable {X : Type} [Reg X] [Fintype X] [DecidableEq X]

/-- No disjointness between the two projections is required. -/
theorem write_masked {u : X → Bits M} {x : X → Word M} (hu : Projection u) (hx : Projection x) :
    Reversible 3 (fun z : X × Word (M+1) =>
      (z.1, xorSubset univ z.2 ((maskedWord (u z.1) (x z.1)).val : Word (M+1))))
      ((M+1)*25) 2 := by
  rw [show (M+1)*25 = (univ : Finset (Pos (Word (M+1)))).card*25 by
    rw [card_univ, ← width,width_word]]
  refine and_subset (f := fun z => ((maskedWord (u z) (x z)).val : Word (M+1))) univ ?_
  intro i
  change Fin (M+1) at i
  by_cases h : i.val < M
  · let j : Fin M := ⟨i.val,h⟩
    have hu' : Projection (fun t : Bits M => t j) := fun l => .inr ⟨(j,l),fun _ => rfl⟩
    have hx' : Projection (fun t : Word M => bit t i) := fun _ => .inr ⟨j,fun _ => rfl⟩
    refine ⟨_,_,hu'.comp hu,hx'.comp hx,?_⟩
    intro t
    rw [at_word,bit_cast _ i.isLt]
    exact maskedWord_bit _ _ j
  · refine ⟨_,_,Projection.const false,Projection.const false,?_⟩
    intro t
    rw [at_word,bit_cast _ i.isLt]
    exact bit_high _ (Nat.le_of_not_gt h)

/-- The comparison has the same cost for every constant threshold.
The rejection bit may already be set when we enter the circuit. -/
theorem compare_projected {u : X → Bits M} {x : X → Word M}
    (hu : Projection u) (hx : Projection x) (a : ℕ) :
    Reversible 3 (fun z : X × Bool =>
      (z.1,z.2 ^^ decide (a ≤ (maskedWord (u z.1) (x z.1)).val)))
      (141*M+144) (2*M+3) := by
  by_cases ha : a ≤ 2^M
  · let b := ((2^M - a : ℕ) : Word (M+1))
    have hm := write_masked hu hx
    have hp := projected_add (A := X) (P := 3) le_rfl (Projection.const b)
    have hs : Reversible 3 (fun z : X × Word (M+1) => (z.1,z.2-b))
        (45*(M+1)+1) (M+1+1) := hp.inverse (fun _ => by simp)
    have hf := bit_control (P := 3) (f := fun z : X × Word (M+1) => bit z.2 M)
      (.inr ⟨.inr ⟨M,by omega⟩,fun _ => rfl⟩)
    have h := ((((hm.seq hp).left Bool).seq hf).seq ((hs.seq hm).left Bool)).view
      (Wiring.swapLast _ _ _)
    refine (Reversible.clean (f := fun z : X × Bool =>
      (z.1,z.2 ^^ decide (a ≤ (maskedWord (u z.1) (x z.1)).val))) h ?_).mono ?_ ?_
    · rintro ⟨v,t⟩
      let y : Word (M+1) := (maskedWord (u v) (x v)).val
      let z := xorSubset univ (zeros (Word (M+1))) y
      change ((v,t ^^ bit (z+b) M),xorSubset univ (z+b-b) y) = _
      simp only [z,xorSubset_zero,add_sub_cancel_right,xorSubset_again]
      rw [show bit (y+b) M = _ from threshold_bit (maskedWord (u v) (x v)) ha]
    · rw [width_word]
      omega
    · rw [width_word]
      omega
  · refine (Reversible.skip.mono (Nat.zero_le _) (Nat.zero_le _)).change ?_
    intro z
    have ht := ZMod.val_lt (maskedWord (u z.1) (x z.1))
    simp [not_le_of_gt (ht.trans (Nat.lt_of_not_ge ha))]

theorem compare3 (M : ℕ) :
    Reversible 3 (fun z : (Bits M × Word M) × Bool =>
      (z.1,z.2 ^^ reject3 z.1.1 z.1.2)) (141*M+144) (2*M+3) :=
  compare_projected Projection.fst Projection.snd 3

theorem compare3_cost (M : ℕ) :
    Alphabet (move (fun z : (Bits M × Word M) × Bool =>
      (z.1,z.2 ^^ reject3 z.1.1 z.1.2))) (9*(141*M+144)) (2*M+3) :=
  Alphabet.of_gates (compare3 M)

end UnitaryQFT.Encoding
