import LinearQFT.BitCode.Machine

/-! Single tape instructions with finite input and output registers. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Block
variable {A B C D : Type} {s u v : Tapes} {n m : ℕ}

def atomic [Finite A] (f : A → Action B) : Block A B where
  State := A
  enter := id
  code a := (f a).map .inr

theorem single [Finite A] {f : A → Action B} {a b} (h : (f a).run s = (b,u)) :
    (atomic f).Runs a s b u 1 := by
  apply Path.step (y := .inr b) (u := u) (n := 0)
  · change ((f a).map (@Sum.inr A B)).run s = _
    rw [Action.run_map,h]
    rfl
  · exact .nil _ _

def put [Finite A] (t : Port) (b : A → Bool) (k : A → B) : Block A B :=
  atomic fun a => .push t (b a) (k a)

def pop [Finite A] (t : Port) (k : A → Option Bool → B) : Block A B :=
  atomic fun a => .read t (k a)

def jump [Finite A] (k : A → B) : Block A B := pop .workB (fun a _ => k a)

variable [Finite A]

theorem write (t : Port) (b : A → Bool) (k : A → B) (a : A) (s : Tapes) :
    (put t b k).Runs a s (k a) (Function.update s t (b a :: s t)) 1 :=
  single rfl

theorem fetch (t : Port) (k : A → Option Bool → B) (a : A) (s : Tapes) :
    (pop t k).Runs a s (k a (s t).head?) (Function.update s t (s t).tail) 1 := by
  apply single
  cases h : s t with
  | nil =>
    have he : Function.update s t [] = s := by rw [← h,Function.update_eq_self]
    simp [Action.run,h,he]
  | cons b w => simp [Action.run,h]

theorem branch (k : A → B) (a : A) (h : s .workB = []) :
    (jump k).Runs a s (k a) s 1 := by
  apply single
  simp [Action.run,h]

omit [Finite A] in
theorem Runs.change {P : Block A B} {a b c} (h : P.Runs a s b u n)
    (hb : b = c) (hu : u = v) : P.Runs a s c v n := by subst c v; exact h

end Block

end LinearQFT.BitCode
