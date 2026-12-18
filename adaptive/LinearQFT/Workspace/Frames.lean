import LinearQFT.Control.Width
import LinearQFT.Control.Product

/-!
The controller never needs to retain old measurement rows when it leaves
their scope. A live frame contains at most a fixed number of rows of
length at most 8(W+1). Here W is the integer field width.
-/

namespace LinearQFT.Control

def columns (w : ℕ) := 8*(w+1)

structure Resident (w k : ℕ) (s : State) : Prop where
  width : s.width = w
  fit : s.Fits k
  support : ∀ i j, k ≤ i ∨ columns w ≤ j → s.rows i j = 0

def FrameBound (f : State → State → Prop) : Prop :=
  ∀ k, ∃ l, ∀ {w s t}, Resident w k s → f s t → Resident w l t

variable {s t : State} {w k l : ℕ} {f g : State → State → Prop}

theorem Resident.mono (h : Resident w k s) (hkl : k ≤ l) : Resident w l s :=
  ⟨h.width,h.fit.mono hkl,fun i j he => h.support i j (by omega)⟩

theorem Resident.push (h : Resident w k s) {r : ℕ → ℕ}
    (hr : ∀ i, r i < 2^s.width) (hs : ∀ i, columns s.width ≤ i → r i = 0) :
    Resident w (k+1) (s.push r) := by
  refine ⟨h.width,(h.fit.mono (Nat.le_succ k)).push ?_,?_⟩
  · intro j
    exact (low_bound _ _ (hr j)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rintro (_|i) j h'
    · apply hs
      rw [h.width]
      omega
    · exact h.support _ _ (by omega)

theorem Resident.bind (h : Resident w k s) {x b : ℕ}
    (hx : bits x ≤ b*(s.width+1)) :
    Resident w (k+b+1) (s.bind x) := by
  refine ⟨h.width,(h.fit.mono (by omega : k ≤ k+b+1)).bind
    (hx.trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
  rintro (_|i) j h'
  · change unitRow x j = _
    rw [unitRow,if_neg (by unfold columns at h'; omega)]
  · exact h.support _ _ (by omega)

theorem FrameBound.union (ha : FrameBound f) (hb : FrameBound g) :
    FrameBound (fun s t => f s t ∨ g s t) := by
  intro k
  obtain ⟨i,hi⟩ := ha k
  obtain ⟨j,hj⟩ := hb k
  refine ⟨max i j,?_⟩
  intro w s t hs h
  rcases h with h | h
  · exact (hi hs h).mono (le_max_left _ _)
  · exact (hj hs h).mono (le_max_right _ _)

theorem FrameBound.before (ha : FrameBound f) :
    FrameBound (fun s t => s = t ∨ f s t) :=
  union (fun k => ⟨k,fun _ e => e ▸ ‹Resident _ _ _›⟩) ha

theorem FrameBound.counter (ha : FrameBound f) (n : Term) :
    FrameBound (fun s t => ∃ j : Fin (n.eval s), f (s.bind j.val) t) := by
  intro k
  obtain ⟨l,hl⟩ := ha (k+(k+n.weight)+1)
  refine ⟨l,?_⟩
  rintro w s t h ⟨j,hj⟩
  exact hl (h.bind ((bits_mono j.isLt.le).trans (n.bound h.fit))) hj

theorem FrameBound.times (ha : FrameBound f) (x y : Term) :
    FrameBound (fun s t =>
      f (s.bind (shiftAdd (x.eval s) (y.eval s) (bits (x.eval s)))) t) := by
  intro k
  obtain ⟨l,hl⟩ := ha (k+((k+x.weight)+(k+y.weight))+1)
  refine ⟨l,?_⟩
  intro w s t h hu
  apply hl _ hu
  apply h.bind
  rw [add_mul]
  exact (shiftAdd_bound _ _ _).trans (Nat.add_le_add (x.bound h.fit) (y.bound h.fit))

end LinearQFT.Control
