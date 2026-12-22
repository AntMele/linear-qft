import UnitaryQFT.Printer.Arithmetic

/-! A conditional pays only for the selected branch. The hypotheses on the two subfamilies may therefore use the outcome of the test. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

abbrev Test (S : Frame) (P : S → Prop) [DecidablePred P] :=
  FastNat S (fun i => (decide (P i)).toNat)

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {P : S → Prop} [DecidablePred P]

def Frame.yes (S : Frame) (P : S → Prop) := S.restrict P
def Frame.no (S : Frame) (P : S → Prop) := S.restrict (fun i => ¬P i)

theorem Budget.split (b : Budget (S.yes P) (fun i => g i.val) (fun i => x i.val))
    (c : Budget (S.no P) (fun i => g i.val) (fun i => x i.val)) : Budget S g x := by
  obtain ⟨d,b⟩ := b
  obtain ⟨e,c⟩ := c
  refine ⟨max d e, fun i => ?_⟩
  by_cases hi : P i
  · exact (b ⟨i,hi⟩).trans (Nat.mul_le_mul_left _ (units.mono (le_max_left ..) i))
  · exact (c ⟨i,hi⟩).trans (Nat.mul_le_mul_left _ (units.mono (le_max_right ..) i))

theorem Builds.split (t : Test S P)
    (u : Builds (S.yes P) (fun i => g i.val) (fun i => f i.val))
    (v : Builds (S.no P) (fun i => g i.val) (fun i => f i.val)) : Builds S g f := by
  obtain ⟨a,ha,ca⟩ := t.quick
  obtain ⟨b,hb,cb⟩ := u
  obtain ⟨c,hc,cc⟩ := v
  let z (i : S) := if P i then b.run (S.bank i) (S.input i) else c.run (S.bank i) (S.input i)
  have he (i : S) : (Prog.branch a b c).run (S.bank i) (S.input i) =
      ⟨(z i).out,Time S a i+(z i).cost+((decide (P i)).toNat.size+1)⟩ := by
    have hu := ha i
    unfold Out at hu
    by_cases h : P i <;> simp [Prog.run,hu,z,h,Cell.val,Time]
  have hv : Budget S g (fun i => (z i).cost) := by
    refine Budget.split (P:=P) (cb.le fun i => ?_) (cc.le fun i => ?_)
    · rw [show z i.val = _ from if_pos i.property]
      exact le_rfl
    · rw [show z i.val = _ from if_neg i.property]
      exact le_rfl
  refine ⟨.branch a b c, fun i => ?_, (((ca.scale g).add hv).add
    ((Budget.inc t.bits).scale g)).le fun i => ?_⟩
  · rw [Out,he]
    change (z i).out = _
    by_cases hi : P i
    · rw [show z i = _ from if_pos hi]
      exact hb ⟨i,hi⟩
    · rw [show z i = _ from if_neg hi]
      exact hc ⟨i,hi⟩
  · rw [Time,he]

theorem FastNat.split (t : Test S P)
    (u : FastNat (S.yes P) (fun i => x i.val))
    (v : FastNat (S.no P) (fun i => x i.val)) : FastNat S x :=
  ⟨Builds.split t u.quick v.quick,Budget.split (P:=P) u.bits v.bits⟩

theorem FastNat.choose (t : Test S P)
    (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => if P i then x i else y i) := by
  refine FastNat.split t ?_ ?_
  · simpa only [if_pos (Subtype.property _)] using u.pull (Along.restrict S P)
  · convert v.pull (Along.restrict S (fun i => ¬P i)) using 1
    funext i
    exact if_neg i.property

end UnitaryQFT.Preprocessing.Wired.Printer
