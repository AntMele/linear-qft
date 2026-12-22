import UnitaryQFT.Gather.Ranks

/-! Combine adjacent replies, make one recursive call, and append the last reply if the requested count was odd. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


variable (r : Reducer B)

def tail (m n : ℕ) (t : Fin (Width m n) → B) (i : Fin m) :=
  t (place (.inl i))

def adjacents (m n : ℕ) (t : Fin (Width m n) → B) (i : Fin n) :=
  r.join (t (place (.inr (.inl i)))) (t (place (.inr (.inr i))))

def combineBack (x : Data m p A) (back : (Fin n → B) → Fin m → B)
    (t : Fin (Width m n) → B) (i : Fin m) :=
  r.join (back (adjacents r m n t) i) (trim r (oddRows x).1 (tail m n t) i)

theorem doubled (tag : Fin m → ℕ → Fin n) (t : Fin (Width m n) → B) (i : Fin m)
    (j : ℕ) (hj : j < amount x i/2) :
    adjacents r m n t (tag i j) = r.group2 (t ∘ atRank x tag i) j := by
  have he : (2*j+1)/2 = j := by omega
  have he' : (2*j)/2 = j := by omega
  simp [adjacents,Reducer.group2,atRank,turn,side,he,he',hj,show (2*j+1)%2 = 1 by omega]

theorem paired {back : (Fin n → B) → Fin m → B} (h : Tracks r (downs x) y back) :
    Tracks r x (combine x y) (combineBack r x back) := by
  obtain ⟨tag,hg,he⟩ := h
  refine ⟨atRank x tag,next_rank hg,fun t i => ?_⟩
  rw [combineBack,he,half_amount,r.halve (t ∘ atRank x tag i)]
  refine congrArg₂ r.join (r.congr (doubled r tag t i)) ?_
  simp [trim,odd_iff,tail,atRank]

theorem single (h : total x ≤ 1) :
    Tracks r x (oddRows x) (trim r (oddRows x).1) := by
  have hh (i : Fin m) : amount x i ≤ 1 :=
    (single_le_sum (f:=amount x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  refine ⟨fun i _ => i,⟨fun i j hj => ?_,fun i j hj => ?_,fun i j i' j' hj hj' hd => ?_⟩,
    fun t i => ?_⟩
  · rw [odd_iff]
    have := hh i;omega
  · have := hh i
    rw [odd_value _ _ (by omega),show 2*(amount x i/2) = j by omega]
  · have := hh i;have := hh i'
    exact ⟨hd,by omega⟩
  · have := hh i
    rcases (by omega : amount x i = 0 ∨ amount x i = 1) with hi|hi <;>
      simp [trim,odd_iff,hi,Reducer.scan,r.left]

end Gather

end UnitaryQFT.Preprocessing.Wired
