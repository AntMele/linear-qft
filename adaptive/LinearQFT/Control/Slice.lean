import LinearQFT.Control.Ripple

/-! Generating the copy and gradient loops from three slice parameters. -/

namespace LinearQFT.Control
open Assembly

variable {X Y : Type} {s : Scope X} {v : X → Slice} {y : X → Span}
  {a b k p : X → ℕ} {c : X → Prop} [DecidablePred c]

abbrev Knows (s : Scope X) (c : X → Prop) [DecidablePred c] :=
  Known s (fun i => (decide (c i)).toNat)

theorem Known.le (ha : Known s a) (hb : Known s b) : Knows s (fun x => a x ≤ b x) := by
  apply (ha.lt hb.succ).change
  intro i
  simp [Nat.lt_succ_iff]

theorem Known.and {d : X → Prop} [DecidablePred d] (hc : Knows s c) (hd : Knows s d) :
    Knows s (fun x => c x ∧ d x) := by
  apply (hc.ite hd (Known.lit s 0)).change
  intro i
  by_cases h : c i <;> simp [h]

structure SliceArgs (s : Scope X) (v : X → Slice) : Prop where
  start : Located s (fun i => (v i).start)
  width : Known s (fun i => (v i).width)
  shift : Known s (fun i => (v i).shift)

namespace SliceArgs

theorem full (hy : Located s y) (hp : Known s p) :
    SliceArgs s (fun i => ⟨y i,p i,0⟩) := ⟨hy,hp,.lit _ _⟩

theorem pull (h : SliceArgs s v) (r : Y → X) :
    SliceArgs (fun i => s (r i)) (fun i => v (r i)) :=
  ⟨h.start.pull r,h.width.pull r,h.shift.pull r⟩

theorem push (h : SliceArgs s v) (r : X → ℕ → ℕ) :
    SliceArgs (fun i => (s i).push (r i)) v :=
  ⟨h.start.push r,h.width.push r,h.shift.push r⟩

theorem inside (h : SliceArgs s v) (n : X → ℕ) :
    SliceArgs (loop s n) (fun i => v i.1) :=
  ⟨h.start.inside n,h.width.inside n,h.shift.inside n⟩

theorem active (h : SliceArgs s v) (hk : Known s k) :
    Knows s (fun i => (v i).shift ≤ k i ∧ k i-(v i).shift < (v i).width) :=
  Known.and (h.shift.le hk) ((hk.sub h.shift).lt h.width)

theorem source (h : SliceArgs s v) (hk : Known s k) :
    Named s (fun i => (v i).start.get (k i-(v i).shift)) :=
  h.start.get (hk.sub h.shift)

end SliceArgs

namespace Writes

theorem onlyIf {t : X → Tape} (hc : Knows s c) (ht : Constant s t) :
    Constant s (fun i => if c i then t i else []) := by
  apply branch (c := c) hc
  · exact (ht.pull (fun i : Subtype c => i.val)).change (fun i => (if_pos i.property).symm)
  · exact (nil _).change (fun i => (if_neg i.property).symm)

theorem loadSource {w : X → Wire} (hv : SliceArgs s v) (hk : Known s k) (hw : Named s w) :
    Constant s (fun i => load ((v i).get (k i)) (w i)) := by
  apply (onlyIf (hv.active hk) (cnot (hv.source hk) hw)).change
  intro i
  unfold Slice.get
  split <;> rfl

theorem loadValue {w : X → Wire} {z : X → Bool} (hz : Known s (fun i => (z i).toNat))
    (hw : Named s w) : Constant s (fun i => load (.lit (z i)) (w i)) := by
  have hh : Knows s (fun i => z i = true) := hz.change (by simp)
  apply (onlyIf hh (flip hw)).change
  intro i
  cases z i <;> rfl

theorem copySlice (hv : SliceArgs s v) (hy : Located s y) (hp : Known s p) :
    Writes s (fun i => copy (p i) (v i).get (y i)) p := by
  let j := Known.index s p
  exact times hp false (loadSource (hv.inside p) j ((hy.inside p).get j))

theorem copyValue {z : ∀ i, Word (p i)} (hz : Known s (fun i => (z i).val)) (hy : Located s y)
    (hp : Known s p) :
    Writes s (fun i => copy (p i) (fun j => .lit (bit (z i) j)) (y i)) p := by
  have j := Known.index s p
  exact times hp false (loadValue (z := fun a : Steps p => bit (z a.1) a.2.val) ((hz.inside p).test j)
    ((hy.inside p).get j))

theorem loadAngle {z : ∀ i, Word (p i)} (hv : SliceArgs s v) (hk : Known s k)
    (hz : Known s (fun i => (z i).val)) (hp : Known s p) (hw : ∀ i, p i ≤ (s i).width) :
    Constant s (fun i => rotateSource ((v i).get (k i)) (z i)) := by
  apply (onlyIf (hv.active hk) (angle (z := z) (hv.source hk) hp hz hw)).change
  intro i
  unfold Slice.get
  split <;> rfl

theorem gradient {z : ∀ i, Word (p i)} (hv : SliceArgs s v) (hz : Known s (fun i => (z i).val))
    (hp : Known s p) (hw : ∀ i, p i ≤ (s i).width) :
    Writes s (fun i => gradientTape (v i).get (z i)) p := by
  have j := Known.index s p
  have hh : ∀ i : Steps p, p i.1 ≤ (loop s p i).width := fun i => hw i.1
  have h1 := (hz.inside p).shl j (fun i => i.2.isLt.le.trans (hh i))
  have h2 := (h1.low (hp.inside p) hh).change
    (g := fun i => (z i.1 * 2^i.2.val).val) (fun _ => (shift_numerator _ _).symm)
  exact times hp false (loadAngle (z := fun i => z i.1 * 2^i.2.val) (hv.inside p) j h2
    (hp.inside p) hh)

end Writes
end LinearQFT.Control
