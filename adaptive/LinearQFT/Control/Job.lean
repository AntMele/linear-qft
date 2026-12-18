import LinearQFT.Control.Index

/-!
Each job is generated in O(b+1) word operations. The same program
handles couplings, full transforms and the short final transform.
-/

namespace LinearQFT.Control
open Assembly

variable {X : Type} {s : Scope X} {c : X → Cell} {r b n k : X → ℕ} {odd : X → Bool}

theorem bit_length (b : ℕ) : bits b ≤ b+1 :=
  Nat.add_le_add_right (Nat.log_le_self _ _) _

namespace Drives

theorem singleJob (hc : CellArgs s c) (hb : Known s b) (hr : Known s r)
    (ho : Known s (fun i => (odd i).toNat)) (hw : ∀ i, 2*b i ≤ (s i).width)
    (h3 : ∀ i, 3 ≤ (s i).width) :
    Drives s (fun i => (job data (b i) (r i) (odd i)).traces (2*b i) (c i))
      (fun i => 2*b i) := by
  let q := fun i => r i-b i
  have hq : Known s q := hr.sub hb
  have hv := (Located.fixed s data).drop hq
  have ht : Knows s (fun i => odd i = true) := ho.change (by simp)
  apply branch ht
  · let f := fun i : {i // odd i = true} => i.val
    have hu : SliceArgs s (fun i => upper (data.drop (q i)) (b i) (q i)) :=
      ⟨hv,hb,hb.double.sub (hb.add (hb.min hq))⟩
    have hl : SliceArgs s (fun i => lower data (b i) (q i)) :=
      ⟨(Located.fixed _ data).drop (hq.sub hb),hb.min hq,Known.lit _ 0⟩
    apply (coupling (hc.ext (ScopeExt.pull s f)) (hu.pull f) (hl.pull f) (hb.double.pull f)
      (fun a => hw a.val) (fun a => h3 a.val)).change
    intro i
    rw [job,if_pos i.property]
    rfl
  · let f := fun i : {i // ¬odd i = true} => i.val
    have ha (i : X) : min (r i) (b i) ≤ 2*b i := by omega
    apply (transform (hc.ext (ScopeExt.pull s f)) (hv.pull f) ((hr.min hb).pull f)
      (hb.double.pull f) (fun a => ha a.val) (fun a => hw a.val) (fun a => h3 a.val)).change
    intro i
    rw [job,if_neg i.property]
    rfl

theorem indexed (hc : CellArgs s c) (hb : Known s b) (hn : Known s n) (hk : Known s k)
    (hw : ∀ i, 2*b i ≤ (s i).width) (h3 : ∀ i, 3 ≤ (s i).width) :
    Drives s (fun i => (atJob data (b i) (n i) (k i)).traces (2*b i) (c i))
      (fun i => 2*b i) := by
  let v := fun i => b i * (k i/2)
  have he : ScopeExt s (fun i => (s i).bind (v i)) id := fun h => Known.bind h v
  have hr := (hn.bind v).sub (Known.bound s v)
  have ho := (hk.test (Known.lit _ 0)).bind v
  have hh := singleJob (odd := fun i => (k i).testBit 0) (hc.ext he) (hb.bind v) hr ho hw h3
  apply (product (g := fun i => 2*b i) hb hk.half hh).scale 2
  intro i
  have := bit_length (b i)
  omega

end Drives
end LinearQFT.Control
