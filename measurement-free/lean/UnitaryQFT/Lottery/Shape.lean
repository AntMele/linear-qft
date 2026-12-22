import UnitaryQFT.Lottery.Labels

/-! The row label and the requested choices determine a unique term of the expansion. Conversely a term determines the label and all the choices it uses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def tickets : Label k → Fin 3 → Ticket k
  | none => fun _ => none
  | some (.inl j) => ![some j,none,none]
  | some (.inr u) => ![u.1,u.2.1,u.2.2]

def size : Ticket k → ℕ
  | none => 0
  | some j => j.val

theorem size_val (u : Ticket k) : size u = (put u).2.val := by cases u <;> simp [size,put]

def attach (p : ℕ) : (t : Ticket k) → Sequence p (size t) → Factor p k
  | none, _ => none
  | some j, z => some ⟨j,z⟩

def ticket : Factor p k → Ticket k
  | none => none
  | some u => some u.1

def picks : (u : Factor p k) → Sequence p (size (ticket u))
  | none => Fin.elim0
  | some u => u.2

@[simp] theorem attach_picks (u : Factor p k) :
    attach p (ticket u) (picks u) = u := by cases u <;> rfl

@[simp] theorem size_none : size (k:=k) none = 0 := rfl
@[simp] theorem size_some (j : Degree k) : size (some j) = j.val := rfl

theorem joinSequence {u : Ticket k} (x y : Sequence p (size u))
    (h : attach p u x = attach p u y) : x = y := by
  cases u with
  | none => funext i; exact Fin.elim0 i
  | some j => simpa [attach] using h

abbrev Payload (p : ℕ) (u : Label k) := ∀ i, Sequence p (size (tickets u i))

def assemble (p : ℕ) : (u : Label k) → Payload p u → Row p k
  | none, _ => none
  | some (.inl j), z => some (.inl ⟨j,z 0⟩)
  | some (.inr u), z => some (.inr (attach p u.1 (z 0),
    attach p u.2.1 (z 1),attach p u.2.2 (z 2)))

def shape : Row p k → Label k
  | none => none
  | some (.inl j) => some (.inl j.1)
  | some (.inr u) => some (.inr (ticket u.1,ticket u.2.1,ticket u.2.2))

@[simp] theorem ticket_attach (u : Ticket k) (x : Sequence p (size u)) :
    ticket (attach p u x) = u := by cases u <;> rfl

@[simp] theorem shape_assemble (u : Label k) (x : Payload p u) :
    shape (assemble p u x) = u := by
  rcases u with _|j|u <;> simp [shape,assemble]

def factor : Row p k → Fin 3 → Factor p k
  | none => fun _ => none
  | some (.inl j) => ![some j,none,none]
  | some (.inr u) => ![u.1,u.2.1,u.2.2]

theorem factors (u : Label k) (x : Payload p u) (i : Fin 3) :
    factor (assemble p u x) i = attach p (tickets u i) (x i) := by
  rcases u with _|j|u <;> fin_cases i <;> rfl

theorem assemble_inj (u : Label k) : Function.Injective (assemble p u) := by
  intro x y he
  funext i
  exact joinSequence _ _ (by rw [←factors,←factors,he])

theorem tickets_shape (u : Row p k) (i : Fin 3) : tickets (shape u) i = ticket (factor u i) := by
  rcases u with _|j|u <;> fin_cases i <;> rfl

theorem row_ext {u v : Row p k} (ht : shape u = shape v)
    (hf : ∀ i, factor u i = factor v i) : u = v := by
  rcases u with _|j|x <;> rcases v with _|j'|y <;> try simp [shape] at ht
  · rfl
  · simpa [factor] using hf 0
  · have h0 := hf 0
    have h1 := hf 1
    have h2 := hf 2
    exact congrArg (fun z => some (Sum.inr z)) (Prod.ext h0 (Prod.ext h1 h2))

theorem assemble_surj (u : Row p k) : ∃ z, assemble p (shape u) z = u := by
  have item (t : Ticket k) (v : Factor p k) (ht : t = ticket v) :
      ∃ y, attach p t y = v := by
    subst t
    exact ⟨picks v,attach_picks v⟩
  choose z hz using fun i => item _ _ (tickets_shape u i)
  exact ⟨z,row_ext (shape_assemble _ _) (fun i => (factors _ _ i).trans (hz i))⟩

end Lottery

end UnitaryQFT.Preprocessing.Wired
