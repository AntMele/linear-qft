import HexagonV2.Banks.Output

/-!
# Correctness of the output lookup

The first interval contains output words. The second contains frequencies,
including the sign bit at the boundary of the accepted window.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem high_ok (ht : t < q) (h : q*(g+1) = m*2^D)
    (hd : q ∣ 2^D) (hm : m*2^D = 2^p) (y : In q g) (z : Table m D u)
    (he : ∀ e, atBit z (highDst u h e) =
      atBit ((lastMap q g).symm y,y) (highSrc q g e))
    (i : Fin m) (a : Label p) (hlegal : legal q t g D i.val a.1) :
    yes (request .high q D u true (i.val:Word p) a) (z.1 i) z.2 ↔
      reads .high y a = true := by
  obtain ⟨hw,hrow,_,hr⟩ := hlegal
  have hb : right a.1 < q := by split_ifs at hr <;> omega
  let s : Pair q g := (⟨word a.1,hw⟩,⟨right a.1,hb⟩)
  have heq := packet_eq h hd s i hrow
  have hf : far .high D i.val a = false := rfl
  rw [reads,highTest,dif_pos hw]
  cases hbit : hi a.1
  · have hh : here .high q D i.val a = (seg 0 (offset D s)).val := by
      simp [here,hbit,seg,offset,addr,s]
    have hy := he (.inl s)
    rw [highDst,heq] at hy
    rw [yes_local i (row_lt hm i) hf hh,hy]
    change (((lastMap q g).symm y).2 ⟨word a.1,hw⟩).val.testBit (right a.1) = true ↔ _
    rw [output_word]
    rfl
  · have hh : here .high q D i.val a = (seg 1 (offset D s)).val := by
      simp [here,hbit,seg,offset,addr,s]
    have hy := he (.inr s)
    rw [highDst,heq] at hy
    rw [yes_local i (row_lt hm i) hf hh,hy]
    rfl

end HexagonV2.Banks
