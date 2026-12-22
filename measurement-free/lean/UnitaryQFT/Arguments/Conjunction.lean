import UnitaryQFT.Logic.Edges
import UnitaryQFT.Encoding.Random

/-! Each output bit is the conjunction of one wire from each of two inputs. The same input bit may control several outputs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A B D : Type} [Reg A] [Reg B] [Reg D] {n : ℕ}

def productBit (u : Pos A) (v : Pos B) (j : Pos D) : Circuit ((A × B) × D) :=
  double (.inl (.inl u)) (.inl (.inr v)) (.inr j)
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)

def writeProducts (u : Pos D → Pos A) (v : Pos D → Pos B) (l : List (Pos D)) :
    Circuit ((A × B) × D) :=
  ⟨0,fun p => l.flatMap fun i => (productBit (A:=A) (B:=B) (D:=D) (u i) (v i) i).emit p⟩

theorem products_cons (u : Pos D → Pos A) (v : Pos D → Pos B) (i : Pos D) (l : List (Pos D)) :
    writeProducts (A:=A) (B:=B) (D:=D) u v (i::l) =
    seq (productBit (u i) (v i) i) (writeProducts u v l) := by
  refine congrArg (fun f : ∀ n, Place ((A × B) × D) n 0 → List (Gate n) =>
    Circuit.mk (A:=(A × B) × D) 0 (fun {n} => f n)) ?_
  funext n p
  have e₁ : p = fst (a:=0) (b:=0) p := samePlace fun _ => rfl
  have e₂ : p = snd (a:=0) (b:=0) p := samePlace fun _ => rfl
  exact congrArg₂ (· ++ ·)
    (congrArg (productBit (A:=A) (B:=B) (D:=D) (u i) (v i) i).emit e₁)
    (congrArg (writeProducts (A:=A) (B:=B) (D:=D) u v l).emit e₂)

variable (e : Pos D ≃ Fin n) (u : Pos D → Pos A) (v : Pos D → Pos B)

def conjunction : Plan (A × B) D :=
  Plan.clean (writeProducts u v (order (B:=D) e))

theorem products_cost (l : List (Pos D)) : Size (writeProducts (A:=A) (B:=B) (D:=D) u v l)
    (37*l.length) := by
  induction l with
  | nil => exact empty_size _
  | cons i l ih =>
    rw [products_cons,List.length_cons]
    apply Size.mono (Size.seq _ ih) (show 37+37*l.length ≤ _ by omega)
    exact double_size _ _ _

theorem conjunction_cost : (conjunction (A:=A) (B:=B) (D:=D) e u v).Cost (37*n) := by
  apply Plan.clean_cost
  simpa [order] using products_cost (A:=A) (B:=B) (D:=D) u v (order (B:=D) e)

variable [DecidableEq A] [DecidableEq B] [DecidableEq D]
  (f : A × B → D) (hf : ∀ x j, atBit (f x) j = (atBit x.1 (u j) && atBit x.2 (v j)))

include hf in
theorem productBit_has (j : Pos D) :
    Has (productBit (u j) (v j) j)
      (move (fun z => (z.1,xorSubset {j} z.2 (f z.1)))) := by
  refine double_has _ _ _ ?_ ?_
  · intro z
    simp [hf]
  · rintro z (i|i) hi
    · rfl
    · simp [show i ≠ j from fun h => hi (congrArg Sum.inr h)]

variable [Fintype A] [Fintype B] [Fintype D]

include hf in
theorem writeProducts_has (l : List (Pos D)) (hl : l.Nodup) :
    Has (writeProducts u v l)
      (move (fun z => (z.1,xorSubset l.toFinset z.2 (f z.1)))) := by
  induction l with
  | nil =>
    apply (empty_move _).changeMove
    intro z
    exact Prod.ext rfl (bit_ext fun i => by simp)
  | cons j l ih =>
    rw [products_cons]
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    apply ((productBit_has u v f hf j).thenMove (ih ht)).changeMove
    intro z
    refine Prod.ext rfl (bit_ext fun i => ?_)
    by_cases hi : i = j
    · subst i
      simp [hn]
    · simp [hi]

include hf in
theorem conjunction_has : (conjunction e u v).Computes f := by
  have hp := writeProducts_has u v f hf (order (B:=D) e)
    ((List.nodup_finRange n).map e.symm.injective)
  have he : (order (B:=D) e).toFinset = univ := by
    ext i
    simp [order]
    exact e.symm.surjective i
  rw [he] at hp
  exact Plan.clean_has hp (fun _ => Prod.ext rfl (xorSubset_zero _))

end Arguments

end UnitaryQFT.Preprocessing.Wired
