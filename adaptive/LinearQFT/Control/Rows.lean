import LinearQFT.Control.Band

/-!
Physical references that can be resolved in a constant number of word
operations in any inner scope. A row is described by a formula for the
two addresses, so computing one address never requires scanning the row.
-/

namespace LinearQFT.Control
open Assembly

variable {X Y Z : Type} {s : Scope X} {t : Scope Y} {u : Scope Z}
  {f : Y → X} {g : Z → Y} {v : X → Span} {x y : X → Row} {c : X → Cell}
  {n : X → ℕ} {b : X → Bool}

def ScopeExt (s : Scope X) (t : Scope Y) (f : Y → X) :=
  ∀ {a : X → ℕ}, Known s a → Known t (fun i => a (f i))

theorem ScopeExt.refl (s : Scope X) : ScopeExt s s id := fun h => h
theorem ScopeExt.pull (s : Scope X) (f : Y → X) : ScopeExt s (fun i => s (f i)) f :=
  fun h => Known.pull h f
theorem ScopeExt.push (s : Scope X) (r : X → ℕ → ℕ) :
    ScopeExt s (fun i => (s i).push (r i)) id := fun h => Known.push h r
theorem ScopeExt.inside (s : Scope X) (n : X → ℕ) :
    ScopeExt s (loop s n) Sigma.fst := fun h => Known.inside h n
theorem ScopeExt.trans (h : ScopeExt s t f) (h' : ScopeExt t u g) : ScopeExt s u (f ∘ g) :=
  fun hv => h' (h hv)
theorem Located.ext (hv : Located s v) (h : ScopeExt s t f) :
    Located t (fun i => v (f i)) := by
  obtain ⟨a,b,c⟩ := hv
  exact ⟨h a,h b,h c⟩

structure CellArgs (s : Scope X) (c : X → Cell) : Prop where
  left : Located s (fun i => (c i).1)
  right : Located s (fun i => (c i).2)

structure RowArgs (s : Scope X) (x : X → Row) : Prop where
  resolve : ∀ {Y : Type} {t : Scope Y} {f : Y → X} {j : Y → ℕ}, ScopeExt s t f → Known t j →
    CellArgs t (fun i => x (f i) (j i))

namespace CellArgs

theorem ext (hc : CellArgs s c) (h : ScopeExt s t f) :
    CellArgs t (fun i => c (f i)) := ⟨hc.left.ext h,hc.right.ext h⟩

theorem choose {a : X → Prop} [DecidablePred a] {c' : X → Cell} (ha : Knows s a)
    (hc : CellArgs s c) (hc' : CellArgs s c') :
    CellArgs s (fun i => if a i then c i else c' i) := by
  have he : (fun i => if a i then c i else c' i) =
      fun i => (if a i then (c i).1 else (c' i).1, if a i then (c i).2 else (c' i).2) := by
    funext i; split <;> rfl
  rw [he]
  exact ⟨Located.choose ha hc.left hc'.left,Located.choose ha hc.right hc'.right⟩

end CellArgs

namespace RowArgs

theorem ext (hx : RowArgs s x) (h : ScopeExt s t f) :
    RowArgs t (fun i => x (f i)) := by
  constructor
  intro Z u r j hh hj
  exact hx.resolve (h.trans hh) hj

theorem atIndex (hx : RowArgs s x) (hn : Known s n) :
    CellArgs s (fun i => x i (n i)) := hx.resolve (ScopeExt.refl s) hn

theorem entries (hx : RowArgs s x) (n : X → ℕ) :
    CellArgs (loop s n) (fun j => x j.1 j.2.val) := hx.resolve (ScopeExt.inside _ _) (Known.index s n)

theorem payload (s : Scope X) : RowArgs s (fun _ => Assembly.payload) := by
  constructor
  intro Y t f j _ hj
  exact ⟨⟨.lit _ 4,hj,.lit _ 0⟩,⟨.lit _ 5,hj,.lit _ 0⟩⟩

theorem bank (hb : Known s (fun i => (b i).toNat)) (hn : Known s n) :
    RowArgs s (fun i => Assembly.bank (b i) (n i)) := by
  constructor
  intro Y t f j h hj
  have hh : Knows t (fun i => b (f i) = true) := (h hb).change (by simp)
  have he := (h hn).add hj
  refine ⟨⟨?_,he,.lit _ 0⟩,⟨?_,he,.lit _ 0⟩⟩
  · apply (hh.ite (Known.lit _ 8) (Known.lit _ 6)).change
    intro i
    dsimp only [Assembly.bank,Span.get]
    cases b (f i) <;> rfl
  · apply (hh.ite (Known.lit _ 9) (Known.lit _ 7)).change
    intro i
    dsimp only [Assembly.bank,Span.get]
    cases b (f i) <;> rfl

theorem join (hn : Known s n) (hx : RowArgs s x) (hy : RowArgs s y) :
    RowArgs s (fun i => concatenate (n i) (x i) (y i)) := by
  constructor
  intro Y t f j h hj
  exact CellArgs.choose (hj.lt (h hn)) (hx.resolve h hj) (hy.resolve h (hj.sub (h hn)))

theorem bundle (hb : Known s (fun i => (b i).toNat)) (hn : Known s n) :
    RowArgs s (fun i => bundleRow (n i) (b i)) :=
  join hn.double (payload s) (join hn (bank hb (Known.lit _ 0)) (bank hb hn))

theorem skip (hx : RowArgs s x) (hn : Known s n) :
    RowArgs s (fun i k => x i (n i+k)) := by
  constructor
  intro Y t f j h hj
  exact hx.resolve h ((h hn).add hj)

end RowArgs
end LinearQFT.Control
