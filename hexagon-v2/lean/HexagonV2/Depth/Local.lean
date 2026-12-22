import HexagonV2.Gates.Layers
import UnitaryQFT.Precision.Wires

/-!
# Local matrices on numbered qubits

A matrix supported on S preserves the other bits, and its entries are
independent of their common value. The latter condition is expressed by
flipping any subset of the other bits in the row and column together.
These two properties suffice to prove that disjoint matrices commute.
-/
noncomputable section
namespace HexagonV2
open Matrix UnitaryQFT.Preprocessing UnitaryQFT.Precision
open LinearQFT (Sq)

variable {w : ℕ} {S T : Finset (Fin w)} {U V : Sq (Bits w)}

structure Supported (S : Finset (Fin w)) (U : Sq (Bits w)) : Prop where
  fixed : ∀ x y, U x y ≠ 0 → ∀ i ∉ S, x i = y i
  shift : ∀ b : Bits w, (∀ i ∈ S, b i = false) →
    ∀ x y, U (mix b x) (mix b y) = U x y

private theorem flip_twice (b : Bits w) : Function.Involutive (mix b) := by
  intro x; funext i; simp

namespace Supported

theorem mono (hu : Supported S U) (hst : S ⊆ T) : Supported T U :=
  ⟨fun x y h i hi => hu.fixed x y h i (fun h => hi (hst h)),
   fun b hb => hu.shift b fun i hi => hb i (hst hi)⟩

theorem adj (hu : Supported S U) : Supported S Uᴴ := by
  constructor
  · intro x y h i hi
    exact (hu.fixed _ _ (by simpa using h) i hi).symm
  · intro b hb x y
    simp only [conjTranspose_apply,hu.shift b hb]

theorem mul (hu : Supported S U) (hv : Supported S V) : Supported S (U * V) := by
  constructor
  · intro x y h i hi
    rw [Matrix.mul_apply] at h
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hu.fixed x z (left_ne_zero_of_mul hz) i hi).trans
      (hv.fixed z y (right_ne_zero_of_mul hz) i hi)
  · intro b hb x y
    rw [Matrix.mul_apply,Matrix.mul_apply,
      ← Equiv.sum_comp ((flip_twice b).toPerm _) (fun z => U (mix b x) z * V z (mix b y))]
    exact Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (hu.shift b hb x z)
      (hv.shift b hb z y)

theorem sandwich (hu : Supported S U) (hv : Supported T V) :
    Supported (S ∪ T) (Vᴴ * U * V) := by
  have hv' := hv.mono (Finset.subset_union_right (s₁ := S))
  exact (hv'.adj.mul (hu.mono Finset.subset_union_left)).mul hv'

/-- For each summand, exchange the order of the two local changes.
The new intermediate string is the bitwise XOR of the three old strings. -/
theorem commute (hu : Supported S U) (hv : Supported T V) (hst : Disjoint S T) :
    Commute U V := by
  change U * V = V * U
  ext x y
  let t := mix (mix x y)
  rw [Matrix.mul_apply,Matrix.mul_apply,
    ← Equiv.sum_comp ((flip_twice (mix x y)).toPerm _) (fun z => V x z * U z y)]
  refine Finset.sum_congr rfl ?_
  intro z _
  change U x z * V z y = V x (t z) * U (t z) y
  have eq₁ (i : Fin w) : x i = t z i ↔ z i = y i := by
    simp only [t,mix_apply]; cases x i <;> cases y i <;> cases z i <;> decide
  by_cases h : ∀ i ∈ S, z i = y i
  · have hU : U (t z) y = U x z := by
      have hh := hu.shift (mix z y) (by intro i hi; simp [h i hi]) x z
      have ha : mix (mix z y) x = t z := by
        funext i; simp only [t,mix_apply]; cases x i <;> cases y i <;> cases z i <;> rfl
      have hb : mix (mix z y) z = y := by
        funext i; simp only [mix_apply]; cases z i <;> cases y i <;> rfl
      rwa [ha,hb] at hh
    by_cases h' : ∀ i ∈ T, x i = z i
    · have hV : V x (t z) = V z y := by
        have hh := hv.shift (mix x z) (by intro i hi; simp [h' i hi]) z y
        have ha : mix (mix x z) z = x := by funext i; simp
        have hb : mix (mix x z) y = t z := by
          funext i; simp only [t,mix_apply]; cases x i <;> cases y i <;> cases z i <;> rfl
        rwa [ha,hb] at hh
      rw [hU,hV,mul_comm]
    · have hz : U x z = 0 := by
        by_contra hn
        exact h' fun i hi => hu.fixed x z hn i (Finset.disjoint_left.mp hst.symm hi)
      rw [hU,hz,mul_zero,zero_mul]
  · have hv₁ : V z y = 0 := by
      by_contra hn
      exact h fun i hi => hv.fixed z y hn i (Finset.disjoint_left.mp hst hi)
    have hv₂ : V x (t z) = 0 := by
      by_contra hn
      exact h fun i hi => (eq₁ i).mp (hv.fixed _ _ hn i (Finset.disjoint_left.mp hst hi))
    rw [hv₁,hv₂,mul_zero,zero_mul]

end Supported
end HexagonV2
