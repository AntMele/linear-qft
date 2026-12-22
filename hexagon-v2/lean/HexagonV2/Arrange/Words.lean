import HexagonV2.Scan.Adder
import HexagonV2.Overlap.Circuit
import HexagonV2.Words.List

/-!
# Word coordinates as physical bit positions

An element modulo (2^q)^n has qn qubits. Its digits are obtained by
a permutation of these qubits. We prove the statement bit by bit.
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Wide (q n : ℕ) := ZMod ((2^q)^n)
abbrev Row (q n : ℕ) := Fin n → Word q

def binary (q n : ℕ) : Wide q n ≃+* Word (q*n) :=
  ZMod.ringEquivCongr (pow_mul 2 q n).symm

theorem val_cast {a b : ℕ} (e : a=b) (x : ZMod a) :
    (ZMod.ringEquivCongr e x).val = x.val := by
  subst b
  rw [ZMod.ringEquivCongr_refl_apply]

theorem binary_val (x : Wide q n) : (binary q n x).val = x.val :=
  val_cast _ _

scoped instance wideReg (q n : ℕ) : Reg (Wide q n) where
  Pos := Fin (q*n)
  enc := (binary q n).toEquiv.trans (bitsEquiv (q*n))

@[simp] theorem wide_width (q n : ℕ) : width (Wide q n) = q*n := Fintype.card_fin _

theorem binary_layout (q n : ℕ) : Wiring (binary q n).toEquiv :=
  fun i => ⟨i,fun _ => rfl⟩

@[simp] theorem wide_zero (q n : ℕ) : zeros (Wide q n) = 0 := by
  apply (binary q n).injective
  exact (layout_zero (binary_layout _ _)).trans ((zeros_word _).trans (map_zero _).symm)

theorem at_wide (x : Wide q n) (i : Fin (q*n)) :
    atBit x i = x.val.testBit i.val := by
  change (binary q n x).val.testBit _ = _
  rw [binary_val]

theorem digits_layout (q n : ℕ) : Wiring (digits (2^q) n) := by
  rintro ⟨i,j⟩
  have hh : j.val+q*i.val < q*n := by
    have := Nat.mul_le_mul_left q i.isLt
    rw [Nat.mul_succ] at this; omega
  refine ⟨⟨_,hh⟩,fun x => ?_⟩
  rw [at_wide]
  change bit (digit x i) j.val = x.val.testBit _
  simp only [bit,digit_val,← pow_mul,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,
    Bool.true_and,Nat.testBit_div_two_pow]

theorem join_layout (q : ℕ) : Wiring (Overlap.join (2^q)) := by
  have h : Wiring ((Overlap.join (2^q)).trans (binary q 2).toEquiv) := by
    let r : Word (q*2) ≃+* Word (q+q) := ZMod.ringEquivCongr (by rw [mul_two])
    have hr : Wiring r.toEquiv := by
      intro i
      refine ⟨⟨i.val,by rw [mul_two]; exact i.isLt⟩,fun x => ?_⟩
      change (r x).val.testBit _ = x.val.testBit _
      unfold r
      rw [val_cast]
    have he : ((Overlap.join (2^q)).trans (binary q 2).toEquiv).trans r.toEquiv =
        joinEquiv q q := by
      ext ⟨x,y⟩
      apply ZMod.val_injective
      change (r (binary q 2 (pair x y))).val = (joinWord x y).val
      unfold r
      rw [val_cast,binary_val,pair_val]
      simp [mul_comm]
    have hh := Wiring.join q q
    rw [← he] at hh
    simpa only [Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.trans_refl] using hh.trans hr.symm
  simpa only [Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.trans_refl] using h.trans (binary_layout q 2).symm

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem rows_layout {e : A ≃ B} (h : Wiring e) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Equiv.arrowCongr (Equiv.refl I) e) := by
  rintro ⟨i,j⟩
  obtain ⟨k,hk⟩ := h j
  exact ⟨(i,k),fun x => hk (x i)⟩

end HexagonV2.Arrange
