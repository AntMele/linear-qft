import LinearQFT.BitCode.Compose

/-! Enumerate the finite control states and prove exact simulation by the bit-machine interface. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Block
variable {A B C D : Type} {s u v : Tapes} {n m : ℕ}

def index (S : Type) [Finite S] : S ≃ Fin (Nat.card S) :=
  Finite.equivFin S

def number (P : Block A B) [Finite B] := index (P.State ⊕ B)

def emit {S : Type} {q : ℕ} (e : S → Fin q) : Action S → Instr q
  | .push t b x => .push t b (e x)
  | .read t k => .read t (e (k none)) (e (k (some false))) (e (k (some true)))

variable (P : Block A B) [Finite B] (a : A)

def machine : Machine where
  states := Nat.card (P.State ⊕ B)
  start := P.number (.inl (P.enter a))
  code i := match P.number.symm i with
    | .inl x => emit P.number (P.code x)
    | .inr _ => .stop

theorem next (x : P.State) (s : Tapes) :
    (P.machine a).step (P.number (.inl x),s) =
      Prod.map P.number id ((P.code x).run s) := by
  simp only [Machine.step,machine,Equiv.symm_apply_apply]
  cases P.code x with
  | push => rfl
  | read t k =>
    cases he : s t with
    | nil => simp [emit,Action.run,he]
    | cons b w => cases b <;> simp [emit,Action.run,he]

theorem simulate {x y : P.State ⊕ B} (h : P.Path x s y u n) :
    ∃ k, k ≤ n ∧ (P.machine a).step^[k] (P.number x,s) = (P.number y,u) := by
  induction h with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | mono _ ht ih =>
    obtain ⟨k,hk,he⟩ := ih
    exact ⟨k,hk.trans ht,he⟩
  | step h _ ih =>
    obtain ⟨k,hk,he⟩ := ih
    refine ⟨k+1,by omega,?_⟩
    rw [Function.iterate_succ_apply,P.next,h]
    exact he

theorem returns {b : B} {x y : ℕ} (h : P.Runs a s b u n)
    (hx : u .first = encode x) (hy : u .second = encode y) :
    (P.machine a).Returns s x y n := by
  obtain ⟨k,hk,he⟩ := P.simulate a h
  change (P.machine a).run k s = (P.number (.inr b),u) at he
  refine ⟨k,hk,?_,by rw [he]; exact hx,by rw [he]; exact hy⟩
  rw [Machine.Halt,he]
  simp [machine]

end Block

end LinearQFT.BitCode
