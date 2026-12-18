import LinearQFT.Control.Known

/-! Address descriptors contain only scalar expressions. -/

namespace LinearQFT.Control
open Assembly

structure Locator where
  tag : Term
  index : Term
  pos : Term
deriving Repr

def Locator.eval (s : State) (a : Locator) : Wire :=
  ⟨Register.parse (BitVec.ofNat 4 (a.tag.eval s)) (a.index.eval s),a.pos.eval s⟩

def Locator.weight (a : Locator) := a.tag.weight + a.index.weight + a.pos.weight + 1

variable {X Y : Type} {s : Scope X} {w : X → Wire} {v : X → Span} {i : X → ℕ}

structure Named (s : Scope X) (w : X → Wire) : Prop where
  tag : Known s (fun x => (w x).reg.tag.toNat)
  index : Known s (fun x => (w x).reg.index)
  pos : Known s (fun x => (w x).bit)

def Located (s : Scope X) (v : X → Span) := Named s (fun x => (v x).get 0)

namespace Named

theorem build (h : Named s w) : ∃ a : Locator, ∀ x, a.eval (s x) = w x := by
  obtain ⟨⟨t,ht⟩,⟨i,hi⟩,⟨p,hp⟩⟩ := h
  refine ⟨⟨t,i,p⟩,?_⟩
  intro x
  simp [Locator.eval,ht,hi,hp,Register.parse_tag]

theorem fixed (s : Scope X) (w : Wire) : Named s (fun _ => w) :=
  ⟨.lit _ _,.lit _ _,.lit _ _⟩

theorem pull (h : Named s w) (r : Y → X) : Named (fun y => s (r y)) (fun y => w (r y)) :=
  ⟨h.tag.pull r,h.index.pull r,h.pos.pull r⟩

theorem push (h : Named s w) (r : X → ℕ → ℕ) :
    Named (fun x => (s x).push (r x)) w :=
  ⟨h.tag.push r,h.index.push r,h.pos.push r⟩

theorem inside (h : Named s w) (n : X → ℕ) : Named (loop s n) (fun j => w j.1) :=
  ⟨h.tag.inside n,h.index.inside n,h.pos.inside n⟩

theorem choose {w' : X → Wire} {c : X → Prop} [DecidablePred c]
    (hc : Known s (fun x => (decide (c x)).toNat)) (h : Named s w) (h' : Named s w') :
    Named s (fun x => if c x then w x else w' x) := by
  constructor
  · apply (hc.ite h.tag h'.tag).change
    intro x; split <;> rfl
  · apply (hc.ite h.index h'.index).change
    intro x; split <;> rfl
  · apply (hc.ite h.pos h'.pos).change
    intro x; split <;> rfl

end Named

namespace Located

theorem fixed (s : Scope X) (v : Span) : Located s (fun _ => v) := Named.fixed _ _

theorem pull (h : Located s v) (r : Y → X) :
    Located (fun y => s (r y)) (fun y => v (r y)) := Named.pull h r

theorem push (h : Located s v) (r : X → ℕ → ℕ) :
    Located (fun x => (s x).push (r x)) v := Named.push h r

theorem inside (h : Located s v) (n : X → ℕ) : Located (loop s n) (fun j => v j.1) :=
  Named.inside h n

theorem get (h : Located s v) (hi : Known s i) : Named s (fun x => (v x).get (i x)) :=
  by
    obtain ⟨ht,hk,hp⟩ := h
    exact ⟨ht,hk,hp.add hi⟩

theorem drop (h : Located s v) (hi : Known s i) : Located s (fun x => (v x).drop (i x)) :=
  h.get hi

theorem choose {v' : X → Span} {c : X → Prop} [DecidablePred c]
    (hc : Known s (fun x => (decide (c x)).toNat)) (h : Located s v) (h' : Located s v') :
    Located s (fun x => if c x then v x else v' x) := by
  have he : (fun x => (if c x then v x else v' x).get 0) =
      fun x => if c x then (v x).get 0 else (v' x).get 0 := by
    funext x; split <;> rfl
  rw [Located,he]
  exact Named.choose hc h h'

end Located

end LinearQFT.Control
