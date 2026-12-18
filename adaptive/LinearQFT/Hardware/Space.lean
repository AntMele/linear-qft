import LinearQFT.Hardware.Sample
import LinearQFT.Hardware.Spectator

/-! The number of newly occupied positions on each branch is bounded by the cost on that very branch. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

structure Paid (S T : Set Wire) (t : Tape) (g : ℕ) : Prop where
  finite : T.Finite
  room : S.ncard ≤ T.ncard + g
  cost : Cost t g

namespace Paid
variable {S T R : Set Wire} {s t : Tape} {g k : ℕ}

theorem mono (h : Paid S T t g) (hle : g ≤ k) : Paid S T t k :=
  ⟨h.finite,h.room.trans (by omega),h.cost.mono hle⟩

theorem append (h : Paid S T s g) (j : Paid T R t k) : Paid S R (s++t) (g+k) :=
  ⟨j.finite,by have := h.room; have := j.room; omega,h.cost.append j.cost⟩

theorem same (hs : S.Finite) (h : Cost t g) : Paid S S t g :=
  ⟨hs,by omega,h⟩

end Paid

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S T R : Set Wire} {x : Frame A} {y : Frame B} {z : Frame C} {w : Frame D}
  {F : Process A B} {g : F.Outcome → ℕ} {t : F.Outcome → Tape}

/-- A physical implementation may use different free sets and frames
on different histories, but every branch has a bit-level cost certificate. -/
def Places (F : Process A B) (g : F.Outcome → ℕ) : Prop :=
  ∀ (S : Set Wire), S.Finite → (∀ i, g i ≤ S.ncard) → ∀ x : Frame A,
    ∃ (T : F.Outcome → Set Wire) (y : F.Outcome → Frame B) (t : F.Outcome → Tape),
      Paths S x F T y t ∧ ∀ i, Paid S (T i) (t i) (g i)

omit [Reg B] [DecidableEq B] in
theorem outcome {F : Process A B} (h : F.TP) : Nonempty F.Outcome := by
  by_contra hn
  haveI : IsEmpty F.Outcome := not_nonempty_iff.mp hn
  have hh := h (basis (zeros A))
  simp at hh

namespace Places

theorem bind {G : F.Outcome → Process B C} {u : ∀ i, (G i).Outcome → ℕ}
    (h : Places F g) (k : ∀ i, Places (G i) (u i)) (hp : ∀ i, (G i).TP) :
    Places (F.bind G) (fun j => g j.1 + u j.1 j.2) := by
  intro S hs hk x
  have h₀ : ∀ i, g i ≤ S.ncard := by
    intro i
    obtain ⟨j⟩ := outcome (hp i)
    exact (Nat.le_add_right _ _).trans (hk ⟨i,j⟩)
  obtain ⟨T,y,t,he,hb⟩ := h S hs h₀ x
  have room (i : F.Outcome) (j : (G i).Outcome) : u i j ≤ (T i).ncard := by
    have hu : g i + u i j ≤ S.ncard := hk ⟨i,j⟩
    have ho := (hb i).room
    omega
  choose R z w hw hw' using fun i => k i (T i) (hb i).finite (room i) (y i)
  exact ⟨_,_,_,he.bind hw,fun j => (hb j.1).append (hw' _ j.2)⟩

end Places

end LinearQFT.Hardware
