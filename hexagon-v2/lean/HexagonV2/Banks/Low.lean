import HexagonV2.Banks.Input

/-!
# Correctness of the input lookup

An unshifted bit precedes the requested word. If it is more than one
interval away, the global table supplies it. Otherwise its quotient
determines which of the first two intervals supplies the bit.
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

theorem low_ok (ht : t < q) (h : q*(g+1) = m*2^D)
    (hd : q ∣ 2^D) (hm : m*2^D = 2^p) (hu : q*(g+1) ≤ 2^u)
    (x : In q g) (z : Table m D u)
    (he : ∀ e, atBit z (lowDst h hu e) = atBit (x,x,x) (lowSrc h e))
    (i : Fin m) (a : Label p) (hlegal : legal q t g D i.val a.1) :
    yes (request .low q D u true (i.val:Word p) a) (z.1 i) z.2 ↔
      reads .low x a = true := by
  obtain ⟨hw,hrow,hl,_⟩ := hlegal
  rw [reads,lowTest,dif_pos hw]
  cases hs : shift a.1
  · have hb : left a.1 < q*word a.1 := by simpa [hs] using hl
    have hh : left a.1 / 2^D ≤ i.val :=
      (Nat.div_le_div_right hb.le).trans_eq hrow
    by_cases hfar : left a.1 / 2^D + 1 < i.val
    · have hf : far .low D i.val a = true := by simp [far,hs,hfar]
      let b : Fin (q*(g+1)) :=
        ⟨left a.1,hb.trans_le (Nat.mul_le_mul_left q (hw.le.trans (Nat.le_succ _)))⟩
      let j : Fin (2^u) := ⟨b.val,b.isLt.trans_le hu⟩
      have hy := he (.inr (.inr (.inr b)))
      rw [lowDst] at hy
      rw [yes_global i (row_lt hm i) hf (show there .low a = j.val from rfl),hy]
      exact iff_of_eq (congrArg (· = true) (at_wide x.1 b))
    have hf : far .low D i.val a = false := by simp [far,hs,hfar]
    let j : Fin (2^D) := ⟨left a.1 % 2^D,Nat.mod_lt _ (by positivity)⟩
    by_cases hprev : left a.1 / 2^D < i.val
    · have hp : here .low q D i.val a = (seg 1 j).val := by
        simp [here,hs,hprev,seg,j]
      let i' : Prev m := ⟨i,(Nat.zero_le _).trans_lt hprev⟩
      have hj : (prior i').val = left a.1 / 2^D := by
        have e : i.val = left a.1 / 2^D + 1 :=
          le_antisymm (Nat.le_of_not_gt hfar) hprev
        exact Nat.sub_eq_of_eq_add e
      have hy := he (.inr (.inl (i',j)))
      rw [lowDst] at hy
      rw [yes_local i (row_lt hm i) hf hp,hy]
      change atBit x.1 (wideAddr h (prior i') j) = true ↔ _
      simp only [at_wide,wideAddr,hj]
      change x.1.val.testBit (2^D*(left a.1 / 2^D)+left a.1%2^D) = true ↔ _
      rw [Nat.div_add_mod]
      rfl
    · have hp : here .low q D i.val a = (seg 0 j).val := by
        simp [here,hs,hprev,seg,j]
      have hj : i.val = left a.1 / 2^D := le_antisymm (Nat.le_of_not_gt hprev) hh
      have hy := he (.inl (i,j))
      rw [lowDst] at hy
      rw [yes_local i (row_lt hm i) hf hp,hy]
      change atBit x.1 (wideAddr h i j) = true ↔ _
      simp only [at_wide,wideAddr,hj]
      change x.1.val.testBit (2^D*(left a.1 / 2^D)+left a.1%2^D) = true ↔ _
      rw [Nat.div_add_mod]
      rfl
  · have hb : left a.1 < q := (show left a.1 < t by simpa [hs] using hl).trans ht
    let s : Pair q g := (⟨word a.1,hw⟩,⟨left a.1,hb⟩)
    have heq := packet_eq h hd s i hrow
    have hf : far .low D i.val a = false := by simp [far,hs]
    have hh : here .low q D i.val a = (seg 2 (offset D s)).val := by
      simp [here,hs,seg,offset,addr,s]
    have hy := he (.inr (.inr (.inl s)))
    rw [lowDst,heq] at hy
    rw [yes_local i (row_lt hm i) hf hh,hy]
    rfl

end HexagonV2.Banks
