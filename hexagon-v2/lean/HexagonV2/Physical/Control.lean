import HexagonV2.Physical.Uncompute

/-!
# Control by a computed value

An input has its own output register. Compute that value,
use it as a control and clean it without touching the target again.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

omit [Fintype A] [Fintype B] in
theorem Computes.width_le (hf : Computes f g d) : width B ≤ g := by
  obtain ⟨_,w,_⟩ := hf
  exact (Nat.le_add_right _ _).trans w

theorem Computes.act {k : B → C → C} (hf : Computes f g d)
    (hu : Moves (fun z : B × C => (z.1,k z.1 z.2)) h t) :
    Moves (fun z : A × C => (z.1,k (f z.1) z.2)) (37*g+h) (16*d+18+t) := by
  have p := (hf.clean.left C).view (Wiring.swapLast A C B)
  have q := ((hu.view (Wiring.comm C B)).right A).view (Wiring.assoc A C B)
  refine (((p.seq q).seq p).clean (f:=fun z : A × C => (z.1,k (f z.1) z.2)) ?_).mono
    (by have := hf.width_le; omega) (by omega)
  rintro ⟨x,y⟩
  change ((x,k (xorSubset univ (zeros B) (f x)) y),
    xorSubset univ (xorSubset univ (zeros B) (f x)) (f x)) = _
  rw [xorSubset_zero,xorSubset_again]

theorem Computes.flag {f : A → Bool} (hf : Computes f g d) :
    Moves (fun z : A × Bool => (z.1,z.2 ^^ f z.1)) (18*g) (8*d+9) := by
  apply hf.clean.change
  intro z
  exact Prod.ext rfl (bit_ext fun _ => by simp [toggle])

end HexagonV2.Physical
