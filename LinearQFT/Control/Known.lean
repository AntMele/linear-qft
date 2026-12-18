import LinearQFT.Control.Width

/-!
Known means that one fixed expression computes the indicated value
for all instances. Restricting to a branch or entering a loop does
not require recomputing the enclosing context.
-/

namespace LinearQFT.Control

variable {X Y : Type}
abbrev Scope (X : Type) := X → State
abbrev Steps (n : X → ℕ) := Σ x, Fin (n x)
def loop (s : Scope X) (n : X → ℕ) : Scope (Steps n) := fun j => (s j.1).bind j.2.val

def Known (s : Scope X) (f : X → ℕ) := ∃ e : Term, ∀ x, e.eval (s x) = f x

variable {s : Scope X} {f g k : X → ℕ}

namespace Known

theorem lit (s : Scope X) (a : ℕ) : Known s (fun _ => a) := ⟨.lit a,fun _ => rfl⟩

theorem change (h : Known s f) (he : ∀ x, f x = g x) : Known s g := funext he ▸ h

theorem pull (h : Known s f) (r : Y → X) : Known (fun y => s (r y)) (fun y => f (r y)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun _ => he _⟩

theorem push (h : Known s f) (r : X → ℕ → ℕ) :
    Known (fun x => (s x).push (r x)) f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.lift,fun x => (e.eval_lift _ _).trans (he x)⟩

theorem bind (h : Known s f) (r : X → ℕ) : Known (fun x => (s x).bind (r x)) f :=
  h.push (fun x => unitRow (r x))

theorem inside (h : Known s f) (n : X → ℕ) :
    Known (loop s n) (fun j => f j.1) :=
  (h.pull (fun j : Steps n => j.1)).bind (fun j => j.2.val)

theorem index (s : Scope X) (n : X → ℕ) : Known (loop s n) (fun j => j.2.val) :=
  ⟨.load 0 (.lit 0),fun _ => rfl⟩

theorem load (h : Known s f) (row : ℕ) :
    Known s (fun x => (s x).rows row (f x)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.load row e,fun x => by rw [Term.eval,he]⟩

theorem unary (h : Known s f) (op : Unary) :
    Known s (fun x => op.eval (s x) (f x)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.unary op e,fun x => by rw [Term.eval,he]⟩

theorem binary (h : Known s f) (h' : Known s g) (op : Binary) :
    Known s (fun x => op.eval (s x) (f x) (g x)) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨u,hu⟩ := h'
  exact ⟨.binary op e u,fun x => by rw [Term.eval,he,hu]⟩

theorem add (h : Known s f) (h' : Known s g) :
    Known s (fun x => f x + g x) := h.binary h' .add

theorem sub (h : Known s f) (h' : Known s g) :
    Known s (fun x => f x - g x) := h.binary h' .sub

theorem min (h : Known s f) (h' : Known s g) :
    Known s (fun x => Min.min (f x) (g x)) := h.binary h' .min

theorem succ (h : Known s f) : Known s (fun x => f x + 1) := h.add (lit s 1)

theorem double (h : Known s f) : Known s (fun x => 2 * f x) :=
  (h.add h).change (fun _ => (two_mul _).symm)

theorem times (h : Known s f) (a : ℕ) : Known s (fun x => a * f x) := by
  induction a with
  | zero => simp only [zero_mul]; exact lit s 0
  | succ a ih => simp only [Nat.succ_mul]; exact ih.add h

theorem half (h : Known s f) : Known s (fun x => f x / 2) := h.unary .half

theorem pow (h : Known s f) (hw : ∀ x, f x ≤ (s x).width) :
    Known s (fun x => 2^f x) :=
  (h.unary .pow2).change (by intro x; simp [Unary.eval,hw])

theorem low (h : Known s f) (h' : Known s k) (hw : ∀ x, k x ≤ (s x).width) :
    Known s (fun x => f x % 2^k x) :=
  (h.binary h' .low).change (by intro x; simp [Binary.eval,hw])

theorem shl (h : Known s f) (h' : Known s k) (hw : ∀ x, k x ≤ (s x).width) :
    Known s (fun x => f x <<< k x) :=
  (h.binary h' .shl).change (by intro x; simp [Binary.eval,hw])

theorem test (h : Known s f) (h' : Known s k) :
    Known s (fun x => ((f x).testBit (k x)).toNat) := h.binary h' .test

theorem lt (h : Known s f) (h' : Known s g) :
    Known s (fun x => (decide (f x < g x)).toNat) := h.binary h' .lt

theorem eq (h : Known s f) (h' : Known s g) :
    Known s (fun x => (decide (f x = g x)).toNat) := h.binary h' .eq

theorem ite {c : X → Prop} [DecidablePred c] (hc : Known s (fun x => (decide (c x)).toNat))
    (h : Known s f) (h' : Known s g) : Known s (fun x => if c x then f x else g x) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨u,hu⟩ := h'
  obtain ⟨v,hv⟩ := hc
  refine ⟨.ite v e u,?_⟩
  intro x
  rw [Term.eval,hv,he,hu]
  by_cases hh : c x <;> simp [hh]

theorem neg {z : ∀ x, Word (k x)} (hz : Known s (fun x => (z x).val))
    (hk : Known s k) (hw : ∀ x, k x ≤ (s x).width) :
    Known s (fun x => (-(z x)).val) := by
  apply (((hk.pow hw).sub hz).low hk hw).change
  intro x
  rw [← ZMod.val_natCast,Nat.cast_sub (ZMod.val_lt _).le,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_sub]

end Known
end LinearQFT.Control
