import LinearQFT.Control.Writes

/-! Generating the elementary pulses, including the integer numerators
of the half-angle decompositions. -/

namespace LinearQFT.Control
open Assembly Circuit

variable {X : Type} {s : Scope X} {p : X → ℕ} {a b c : X → Wire}

namespace Writes

theorem pulse {f : X → Pulse} (k : OpCode) (hk : ∀ x, k.eval (s x) = f x) :
    Constant s (fun x => [f x]) :=
  ⟨.emit k,k.weight+1,fun x => ⟨by rw [Kernel.eval,hk],by simp [Kernel.steps]⟩⟩

theorem had (ha : Named s a) : Constant s (fun x => [.H (a x)]) := by
  obtain ⟨k,hk⟩ := ha.build
  exact pulse (.had k) (fun x => congrArg Pulse.H (hk x))

theorem flip (ha : Named s a) : Constant s (fun x => [.X (a x)]) := by
  obtain ⟨k,hk⟩ := ha.build
  exact pulse (.flip k) (fun x => congrArg Pulse.X (hk x))

theorem reset (ha : Named s a) : Constant s (fun x => [.reset (a x)]) := by
  obtain ⟨k,hk⟩ := ha.build
  exact pulse (.reset k) (fun x => congrArg Pulse.reset (hk x))

theorem cnot (ha : Named s a) (hb : Named s b) : Constant s (fun x => [.cx (a x) (b x)]) := by
  obtain ⟨k,hk⟩ := ha.build
  obtain ⟨l,hl⟩ := hb.build
  exact pulse (.cnot k l) (fun x => congrArg₂ Pulse.cx (hk x) (hl x))

theorem angle {z : ∀ x, Word (p x)} (ha : Named s a) (hp : Known s p)
    (hz : Known s (fun x => (z x).val)) (hw : ∀ x, p x ≤ (s x).width) :
    Constant s (fun x => [Assembly.turn (a x) (z x)]) := by
  obtain ⟨k,hk⟩ := ha.build
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hz
  exact pulse (.phase k u v) (fun x => by rw [OpCode.eval,hk,hu,hv,min_eq_left (hw x)]; rfl)

theorem swap (ha : Named s a) (hb : Named s b) :
    Constant s (fun x => swapPulse (a x) (b x)) :=
  ((cnot ha hb).thenDo (cnot hb ha)).thenDo (cnot ha hb)

theorem half_value (d : ℕ) (z : Word d) : (half z).val = z.val := by
  rw [half,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ZMod.val_lt z).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem controlled {z : ∀ x, Word (p x)} (ha : Named s a) (hb : Named s b) (hp : Known s p)
    (hz : Known s (fun x => (z x).val)) (hw : ∀ x, p x + 1 ≤ (s x).width) :
    Constant s (fun x => cp (a x) (b x) (z x)) := by
  have hh : Known s (fun x => (half (z x)).val) :=
    hz.change (fun _ => (half_value _ _).symm)
  have hn := hh.neg (z := fun x => half (z x)) hp.succ hw
  exact ((((angle (z := fun x => half (z x)) ha hp.succ hh hw).thenDo
    (angle (z := fun x => half (z x)) hb hp.succ hh hw)).thenDo (cnot ha hb)).thenDo
    (angle (z := fun x => -half (z x)) hb hp.succ hn hw)).thenDo (cnot ha hb)

theorem toffoli (ha : Named s a) (hb : Named s b) (hc : Named s c)
    (hw : ∀ x, 3 ≤ (s x).width) :
    Constant s (fun x => toff (a x) (b x) (c x)) := by
  let z := half (1 : Word 1)
  have hp := Known.lit s 2
  have h1 := controlled (z := fun _ => z) ha hc hp (Known.lit s z.val) hw
  have h2 := controlled (z := fun _ => z) hb hc hp (Known.lit s z.val) hw
  have h3 := controlled (z := fun _ => -z) hb hc hp (Known.lit s (-z).val) hw
  have h := (h1.thenDo h2).thenDo (((cnot ha hb).thenDo h3).thenDo (cnot ha hb))
  exact ((had hc).thenDo h).thenDo (had hc)

theorem maj (ha : Named s a) (hb : Named s b) (hc : Named s c)
    (hw : ∀ x, 3 ≤ (s x).width) :
    Constant s (fun x => majTape (a x) (b x) (c x)) :=
  ((cnot ha hb).thenDo (cnot ha hc)).thenDo (toffoli hb hc ha hw)

theorem uma (ha : Named s a) (hb : Named s b) (hc : Named s c)
    (hw : ∀ x, 3 ≤ (s x).width) :
    Constant s (fun x => umaTape (a x) (b x) (c x)) :=
  (toffoli hb hc ha hw).thenDo ((cnot ha hc).thenDo (cnot hc hb))

end Writes
end LinearQFT.Control
