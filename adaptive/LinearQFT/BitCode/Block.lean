import LinearQFT.External.BitMachine

/-! Finite control blocks on the eight tapes of the graph interface. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

inductive Action (S : Type) where
  | push (t : Port) (b : Bool) (next : S)
  | read (t : Port) (next : Option Bool → S)

variable {A B C D S T : Type}

def Action.map (f : S → T) : Action S → Action T
  | .push t b q => .push t b (f q)
  | .read t k => .read t (f ∘ k)

def Action.run (s : Tapes) : Action S → S × Tapes
  | .push t b q => (q,Function.update s t (b :: s t))
  | .read t k =>
    match s t with
    | [] => (k none,s)
    | b :: w => (k (some b), Function.update s t w)

theorem Action.run_map (u : Action S) (f : S → T) (s : Tapes) :
    (u.map f).run s = Prod.map f id (u.run s) := by
  cases u with
  | push => rfl
  | read t k => cases h : s t <;> simp [map,run,h]

/-- A block has a fixed finite set of internal control states.
Each step costs one bit operation, including the step that returns. -/
structure Block (A B : Type) where
  State : Type
  [finite : Finite State]
  enter : A → State
  code : State → Action (State ⊕ B)

attribute [instance] Block.finite

namespace Block
variable {P : Block A B} {Q : Block C D}

inductive Path (P : Block A B) :
    (P.State ⊕ B) → Tapes → (P.State ⊕ B) → Tapes → ℕ → Prop
  | nil (x s) : Path P x s x s 0
  | step {x y z s u v n} (he : (P.code x).run s = (y,u)) (h : Path P y u z v n) :
      Path P (.inl x) s z v (1+n)
  | mono {x s y u m n} (h : Path P x s y u m) (hm : m ≤ n) : Path P x s y u n

def Runs (P : Block A B) (a : A) (s : Tapes) (b : B) (u : Tapes) (n : ℕ) :=
  Path P (.inl (P.enter a)) s (.inr b) u n

variable {x y z : P.State ⊕ B} {s u v : Tapes} {n m : ℕ}

theorem Path.trans (h : P.Path x s y u n) (k : P.Path y u z v m) :
    P.Path x s z v (n+m) := by
  induction h with
  | nil => simpa
  | step he _ ih => rw [Nat.add_assoc]; exact .step he (ih k)
  | mono _ h ih => exact (ih k).mono (Nat.add_le_add_right h _)

theorem Path.map (h : P.Path x s y u n) (f : P.State ⊕ B → Q.State ⊕ D)
    (g : P.State → Q.State) (hg : ∀ i, f (.inl i) = .inl (g i))
    (hf : ∀ i, Q.code (g i) = (P.code i).map f) :
    Q.Path (f x) s (f y) u n := by
  induction h with
  | nil => exact .nil _ _
  | step he _ ih =>
    rw [hg]
    exact .step (by rw [hf,Action.run_map,he]; rfl) ih
  | mono _ ht ih => exact ih.mono ht

theorem Runs.mono {a : A} {b : B} (h : P.Runs a s b u n) (hn : n ≤ m) :
    P.Runs a s b u m := Path.mono h hn

end Block

end LinearQFT.BitCode
