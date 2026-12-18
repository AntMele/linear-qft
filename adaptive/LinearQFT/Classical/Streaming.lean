import LinearQFT.Classical.Write

/-!
Verification of the streaming program on arbitrary modular syndromes.
Both masks and the carry array are recycled between passes.
-/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

variable {m h p d D k : ℕ} {a : Mem} {G : Graph m h} {l : Env} {r : Registers m h}
  {v : Fin h → Word p}

theorem initStream_spec (a : Mem) (l : Env) :
    let b := initStream.exec (shape m h p d D) l a
    Keeps a b ∧ AtLayer b 0 (⟨∅,fun _ => 0, fun _ => 0⟩ : Registers m h) := by
  simp only [initStream, exec, tab_exec, eval_zero, size_eq, size]
  refine ⟨?_,?_,?_,?_⟩
  · intro j _ _ _ _ hl hc _; simp [write,hl,hc]
  · intro i; simp [write]
  · intro j; simp
  · simp

theorem advance_spec (ht : Tables G a) (hd : G.Regular d) (hb : G.Bounded D)
    (hv : Words (a .syndrome) v)
    (hr : AtLayer a k r) (hc : ∀ j, r.carry j ≤ D) (hw : ∀ i, r.written i < 2^k)
    (hk : k < p) (hl : l .layer = k) :
    let b := advance.exec (shape m h p d D) l a
    Keeps a b ∧ AtLayer b (k+1) (G.advance d D v k r) := by
  let s := shape m h p d D
  let mask := G.streamInput v k r.carry r.last
  let b := newSyndrome.exec s l a
  let c := binary.exec s l b
  let e := writeBits.exec s l c
  let f := exec s l e (tab .carry 0 .check .h updateCarry)
  have hf : Preserves a b := fun _ _ h _ _ => tab_frame h
  have hm : HasMask (b .unsat 0) mask := by
    intro j
    unfold b newSyndrome
    rw [tab_value eval_zero j.isLt]
    exact needed_spec ht hb hv hr hc hk
      ((Function.update_of_ne (show Var.layer ≠ Var.check by decide) _ _).trans hl)
      (Function.update_self _ _ _)
  obtain ⟨hf',hm'⟩ := binary_spec (p := p) (hf.tables ht) hd hb hm l
  have hp : Preserves a c := hf.trans hf'
  have hc' : AtLayer c k r := by
    constructor
    · rw [hp .last] <;> first | exact hr.last | decide
    · rw [hp .carry] <;> first | exact hr.carry | decide
    · rw [hp .labels] <;> first | exact hr.written | decide
  obtain ⟨he,hr'⟩ := write_spec (a := c) (d := d) (D := D) hc' hm' hk hl hw
  have he' : Keeps a e :=
    fun j x y z u la _ lb => (he j la lb).trans (hp j x y z u)
  have hff : ∀ j, j ≠ .carry → f j = e j := fun _ h => tab_frame h
  refine ⟨fun j x y z u la ca lb => (hff _ ca).trans (he' _ x y z u la ca lb),?_⟩
  change AtLayer f _ _
  constructor
  · rw [hff _ (by decide)]; exact hr'.last
  · intro j
    unfold f
    rw [tab_value eval_zero j.isLt]
    exact carry_spec (he'.tables ht) hb hr'.last hr'.carry hc (Function.update_self _ _ _)
  · rw [hff _ (by decide)]; exact hr'.written

theorem stream_spec (ht : Tables G a) (hd : G.Regular d) (hb : G.Bounded D)
    (hv : Words (a .syndrome) v) (l : Env) :
    let b := stream.exec (shape m h p d D) l a
    Keeps a b ∧ Words (b .labels) (G.decode d D v) := by
  let s := shape m h p d D
  let I := fun n b => Keeps a b ∧ AtLayer b n (G.stream d D v n)
  have he : I p (stream.exec s l a) := by
    rw [stream,exec]
    apply loop_spec I (initStream_spec a l)
    intro k b hk hi
    have hv' : Words (b .syndrome) v := by
      rw [hi.1 .syndrome] <;> first | exact hv | decide
    obtain ⟨hc,hw⟩ := G.stream_bounds d hb v k
    have hh := advance_spec (hi.1.tables ht) hd hb hv' hi.2 hc hw hk (Function.update_self _ k l)
    exact ⟨hi.1.trans hh.1,hh.2⟩
  refine ⟨he.1,fun k hk i => ?_⟩
  rw [he.2.written k hk i, Graph.decode, ZMod.val_natCast,
      Nat.mod_eq_of_lt ((G.stream_bounds d hb v p).2 i)]

end LinearQFT.DecodeRAM
