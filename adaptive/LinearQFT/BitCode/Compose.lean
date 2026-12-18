import LinearQFT.BitCode.Block

/-! Composition and iteration only redirect control flow. They add no operations on the tapes. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Block
variable {A B C D : Type} {s u v : Tapes} {n m : ℕ}

def firstPart (P : Block A B) (Q : Block B C) :
    P.State ⊕ B → (P.State ⊕ Q.State) ⊕ C
  | .inl x => .inl (.inl x)
  | .inr b => .inl (.inr (Q.enter b))

def lastPart (P : Block A B) (Q : Block B C) :
    Q.State ⊕ C → (P.State ⊕ Q.State) ⊕ C
  | .inl y => .inl (.inr y)
  | .inr c => .inr c

def seq (P : Block A B) (Q : Block B C) : Block A C where
  State := P.State ⊕ Q.State
  enter a := .inl (P.enter a)
  code
    | .inl x => (P.code x).map (firstPart P Q)
    | .inr y => (Q.code y).map (lastPart P Q)

theorem Runs.seq {P : Block A B} {Q : Block B C} {a b c}
    (h : P.Runs a s b u n) (k : Q.Runs b u c v m) :
    (P.seq Q).Runs a s c v (n+m) :=
  (Path.map (Q := P.seq Q) h (firstPart P Q) Sum.inl (fun _ => rfl) (fun _ => rfl)).trans
    (Path.map (Q := P.seq Q) k (lastPart P Q) Sum.inr (fun _ => rfl) (fun _ => rfl))

def repeatPart (P : Block A (A ⊕ B)) :
    P.State ⊕ (A ⊕ B) → P.State ⊕ B
  | .inl x => .inl x
  | .inr (.inl a) => .inl (P.enter a)
  | .inr (.inr b) => .inr b

def loop (P : Block A (A ⊕ B)) : Block A B where
  State := P.State
  enter := P.enter
  code x := (P.code x).map (repeatPart P)

theorem Runs.again {P : Block A (A ⊕ B)} {a a' b}
    (h : P.Runs a s (.inl a') u n) (k : P.loop.Runs a' u b v m) :
    P.loop.Runs a s b v (n+m) :=
  (Path.map (Q := P.loop) h (repeatPart P) id (fun _ => rfl) (fun _ => rfl)).trans k

theorem Runs.done {P : Block A (A ⊕ B)} {a b} (h : P.Runs a s (.inr b) u n) :
    P.loop.Runs a s b u n :=
  Path.map (Q := P.loop) h (repeatPart P) id (fun _ => rfl) (fun _ => rfl)

def adapt (P : Block A B) (f : C → A) (g : B → D) : Block C D where
  State := P.State
  enter c := P.enter (f c)
  code i := (P.code i).map (Sum.map id g)

theorem Runs.adapt {P : Block A B} {a b} (h : P.Runs a s b u n)
    (f : C → A) (g : B → D) (c : C) (he : f c = a) :
    (P.adapt f g).Runs c s (g b) u n := by
  subst a
  exact Path.map (Q := P.adapt f g) h (Sum.map id g) id (fun _ => rfl) (fun _ => rfl)

end Block

end LinearQFT.BitCode
