import UnitaryQFT.Synthesis.Block
import UnitaryQFT.Fourier.Comparisons
import UnitaryQFT.Circuit.Routing

/-! Copying the high bits costs one CNOT per bit on each pass. We also
charge for the final permutation of the words. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

scoped instance regBits (n : ℕ) : Reg (BitVec n) where
  Pos := Fin n
  enc := Equiv.ofBijective (fun x i => x.getLsbD i.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · exact fun _ _ h => BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i,hi⟩
    · have e : Fin (2^n) ≃ BitVec n :=
        ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩
      rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Fintype.card_fin])

variable {q k : ℕ}

theorem flags_width (q k : ℕ) : width (Flags q k) = k*(q/2) := by
  unfold Flags
  rw [width_array,Fintype.card_fin]
  exact congrArg (k * ·) (Fintype.card_fin _)

theorem flags_zero (q k : ℕ) : zeros (Flags q k) = 0 := by
  apply bit_ext
  rintro ⟨i,j⟩
  rw [at_zero]
  change false = (0 : BitVec (q/2)).getLsbD j.val
  simp

theorem tag_projection (even : q/2 + q/2 = q) : Projection (tag (q:=q) (k:=k)) := by
  rintro ⟨i,j⟩
  have hj : j.val < q/2 := j.isLt
  refine Or.inr ⟨(i.succ, Sum.inl ⟨j.val + q/2, by omega⟩), fun x => ?_⟩
  change (BitVec.ofNat (q/2) (high (x i.succ).1)).getLsbD j.val =
    (x i.succ).1.val.testBit (j.val + q/2)
  rw [BitVec.getLsbD_ofNat, high, Nat.testBit_div_two_pow, decide_eq_true hj, Bool.true_and]

theorem tag_cost (k : ℕ) (even : q/2 + q/2 = q) :
    Gates 3 (move (xorTag q k)) (k*(q/2)) 0 := by
  have hx : (fun z : Pairs q k × Flags q k =>
      (z.1, xorSubset Finset.univ z.2 (tag z.1))) = xorTag q k := by
    funext z
    refine Prod.ext rfl ?_
    apply bit_ext
    rintro ⟨i,j⟩
    dsimp only
    rw [xorSubset_bit, if_pos (Finset.mem_univ _)]
    exact BitVec.getLsbD_xor.symm
  have h := copy_subset (P:=3) (tag_projection (k:=k) even) Finset.univ
  rw [hx, Finset.card_univ] at h
  rw [← flags_width]
  exact h

theorem pack_wire (q k : ℕ) (b : Bool) : Wiring (pack q k b) := by
  let idx (i : ℕ) := if b then 2*(k+1)-1-i else i
  have get (i : ℕ) (hi : i < 2*(k+1)) (j : Fin q) :
      ∃ s : Fin (q*(2*(k+1))), ∀ x : Register q k,
        bit (part q x.val (idx i)) j = bit x s := by
    have hh : idx i + 1 ≤ 2*(k+1) := by unfold idx; split <;> omega
    have hl := Nat.mul_le_mul_left q hh
    rw [Nat.mul_add, Nat.mul_one] at hl
    refine ⟨⟨j.val + q*idx i, by omega⟩,fun x => ?_⟩
    simp [bit,part_val,wordDigit, ← pow_mul, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, j.isLt]
  rintro ⟨i,j|j⟩
  · exact get (2*i.val) (by omega) j
  · exact get (2*i.val+1) (by omega) j

theorem Compiles.wire {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
    [Reg B] [Fintype B] [DecidableEq B] {g : ℕ} {X : Sq A}
    (hx : Compiles X g) {e f : B ≃ A} (he : Wiring e) (hf : Wiring f) :
    Compiles (X.submatrix e f) (3*width B + g) := by
  have hh := of_gate (routing_cost (hf.trans he.symm) (P:=3))
  rw [max_eq_left (Nat.zero_le _)] at hh
  have h := hh.mul (hx.view hf)
  convert h using 1
  ext i j
  simp [perm_mul]

theorem comparison_cost {a b c : ℕ} (even : q/2 + q/2 = q)
    (ho : Compiles (scanPairs (oddLocal q k false) (k+1)) a)
    (he : Compiles (scanPairs (evenLocal q k) (k+1)) b)
    (hf : Compiles (finalWords q k) c) :
    Compiles (comparisonBlock q k) (a+b+c+6*(q*(2*(k+1)))) := by
  have ht := Compiles.of_gate (tag_cost k even)
  rw [max_eq_left (Nat.zero_le _)] at ht
  have hm : Compiles (markedOdd q k) (k*(q/2) + (a + k*(q/2))) := by
    have hd := ht.mul ((ho.left (Flags q k)).mul ht)
    convert hd using 1
    ext x y
    rw [move_perm, perm_mul, ← move_perm, move_col]
    rfl
  have h := (((hf.mul he).left (Flags q k)).mul hm).hide
  rw [flags_zero, flags_width] at h
  have h' := h.wire (pack_wire q k false) (pack_wire q k true)
  have heq : (zeroBlock (init (Pairs q k) (0 : Flags q k)) (withFlags q k)).submatrix
      (pack q k false) (pack q k true) = comparisonBlock q k := by
    rw [← comparison_block q k even]
    ext x y
    rw [submatrix_apply, read_block]
    rfl
  change Compiles ((zeroBlock _ (withFlags q k)).submatrix _ _) _ at h'
  rw [heq, width_word] at h'
  exact h'.mono (by nlinarith [Nat.mul_le_mul_left k (show q/2 ≤ q by omega)])

end UnitaryQFT
