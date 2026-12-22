import UnitaryQFT.Printer.Choice

/-! Maps of positions can be composed and can depend on a surrounding loop. The condition quantifies over all changes of context, so in particular it applies when the argument is a fresh loop index. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

structure Map (S : Frame) {A B : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)]
    (φ : ∀ i, A i → B i) : Prop where
  on : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {u : ∀ i, A (r i)}, Fast T u →
    Fast T (fun i => φ (r i) (u i))

structure Order (S : Frame) {A B : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)]
    (e : ∀ i, A i ≃ B i) : Prop where
  go : Map S (fun i => ⇑(e i))
  back : Map S (fun i => ⇑(e i).symm)

variable {S T U : Frame} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  [∀ i, Key (I i)] [∀ i, Key (J i)] {u : ∀ i, A i} {v : ∀ i, B i}
  {φ : ∀ i, A i → B i} {ψ : ∀ i, B i → D i} {e : ∀ i, A i ≃ B i} {d : ∀ i, B i ≃ D i}

theorem Map.app (a : Map S φ) (h : Fast S u) : Fast S (fun i => φ i (u i)) :=
  a.on (Along.id S) h

theorem Map.pull (a : Map S φ) (h : Along T S r) : Map T (fun i => φ (r i)) :=
  ⟨fun t => a.on (h.comp t)⟩

theorem Map.const (A : S → Type) [∀ i, Key (A i)] (h : Fast S v) :
    Map S (fun i => fun _ : A i => v i) :=
  ⟨fun t _ _ => h.pull t⟩

theorem Map.refl (S : Frame) (A : S → Type) [∀ i, Key (A i)] :
    Map S (fun i => (id : A i → A i)) := ⟨fun _ _ h => h⟩

theorem Map.thenMap (a : Map S φ) (b : Map S ψ) :
    Map S (fun i => fun j => ψ i (φ i j)) :=
  ⟨fun t _ h => b.on t (a.on t h)⟩

theorem Map.pair {ψ : ∀ i, A i → D i} (a : Map S φ) (b : Map S ψ) :
    Map S (fun i => fun j => (φ i j,ψ i j)) :=
  ⟨fun t _ h => (a.on t h).pair (b.on t h)⟩

theorem Map.prod {ψ : ∀ i, I i → J i} (a : Map S φ) (b : Map S ψ) :
    Map S (fun i => Prod.map (φ i) (ψ i)) :=
  ⟨fun t _ h => (a.on t h.fst).pair (b.on t h.snd)⟩

theorem Map.elim {ψ : ∀ i, D i → B i} (a : Map S φ) (b : Map S ψ) :
    Map S (fun i => Sum.elim (φ i) (ψ i)) := by
  constructor
  intro T r h z hz
  apply hz.either
  · intro U q k j hj he
    simpa only [he,Sum.elim_inl] using a.on (h.comp k) hj
  · intro U q k j hj he
    simpa only [he,Sum.elim_inr] using b.on (h.comp k) hj

theorem Map.sum {ψ : ∀ i, I i → J i} (a : Map S φ) (b : Map S ψ) :
    Map S (fun i => Sum.map (φ i) (ψ i)) := by
  constructor
  intro T r h z hz
  apply hz.either
  · intro U q k j hj he
    simpa only [he,Sum.map_inl] using (a.on (h.comp k) hj).inl (fun i => J (r (q i)))
  · intro U q k j hj he
    simpa only [he,Sum.map_inr] using (b.on (h.comp k) hj).inr (fun i => B (r (q i)))

theorem Order.pull (a : Order S e) (h : Along T S r) : Order T (fun i => e (r i)) :=
  ⟨a.go.pull h,a.back.pull h⟩

theorem Order.refl (S : Frame) (A : S → Type) [∀ i, Key (A i)] :
    Order S (fun i => Equiv.refl (A i)) := ⟨Map.refl _ _,Map.refl _ _⟩

theorem Order.symm (a : Order S e) : Order S (fun i => (e i).symm) := ⟨a.back,a.go⟩

theorem Order.trans (a : Order S e) (b : Order S d) :
    Order S (fun i => (e i).trans (d i)) :=
  ⟨a.go.thenMap b.go,b.back.thenMap a.back⟩

theorem Order.prod {d : ∀ i, I i ≃ J i} (a : Order S e) (b : Order S d) :
    Order S (fun i => Equiv.prodCongr (e i) (d i)) :=
  ⟨a.go.prod b.go,a.back.prod b.back⟩

theorem Order.sum {d : ∀ i, I i ≃ J i} (a : Order S e) (b : Order S d) :
    Order S (fun i => Equiv.sumCongr (e i) (d i)) :=
  ⟨a.go.sum b.go,a.back.sum b.back⟩

end UnitaryQFT.Preprocessing.Wired.Printer
