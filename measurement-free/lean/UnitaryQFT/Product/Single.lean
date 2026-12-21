import UnitaryQFT.Product.Incidence

/-! The single-check estimate for the actual sparse matrices. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix
open scoped Classical
variable {M p b D R T g t : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]

def four (p D : ℕ) [NeZero p] (q : Grid M (Fin 4 × (I × C))) :=
  ∑ i : Fin 4, weight p D (fun z => q (i,z))

omit [Fintype C] in
@[simp] theorem four_zero [NeZero M] : four p D (0 : Grid M (Fin 4 × (I × C))) = 0 := by
  exact sum_eq_zero (fun _ _ => weight_zero)

omit [Fintype C] in
theorem four_faithful [NeZero M] (hp : M+1 = 2^p) (hD : 4 ≤ D)
    (q : Grid M (Fin 4 × (I × C))) (h : four p D q = 0) : q = 0 := by
  funext ⟨i,u⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ i)
  exact congrFun (weight_faithful hp hD _ he) u

namespace Net
variable (G : Net p b I C)

theorem single [NeZero M] (hp : M+1 = 2^p) (hb : 0 < b) (hT : 0 < T)
    (hN : 0 < Fintype.card (I × ZMod p))
    (ht : 2*(b^2*t) ≤ T*Fintype.card (I × ZMod p))
    (ht' : 8*(T^2*t + 20*g^2*(b^2*t)) ≤ T^2*Fintype.card (I × ZMod p))
    (huge : 12800*(R+1)*g^4 ≤ T^2) (hD : D ≤ 32*2^R)
    (margin : 8192*(Fintype.card (Ports b)*Fintype.card C+1) ≤ D)
    (hm : G.Mix g) (hs : G.Sends M) (hr : G.Detects M T) :
    Shear.singleBound (M := M) (weight p D) (four p D) (G.part 0) G.small b (640*(R+1)*g^2) t := by
  apply Shear.single_of_incidence _ _ _ _ hN hT hb ht ht' huge
  intro x q z _ hz
  let X : Fin 5 → Grid M (I × C) := Fin.cases x (fun i z => q (i,z))
  have zero : ∀ v c, G.collect v (G.arrival X v) c + block z v c = 0 := by
    intro v c
    unfold X
    rw [← G.receives hp]
    have h := congrFun hz (v.1,c)
    rw [Pi.add_apply,Pi.zero_apply] at h
    simp only [block,rot,← mul_add,h,mul_zero]
  let V := G.overload D T X
  let Y := V ∪ active p D z
  let U (a : ℕ) (i : Fin 5) : ℝ := ((degree b i * weight p a (X i) : ℕ) : ℝ)
  refine ⟨V.card,Y.card,U D,U 32,by positivity,by positivity,
    fun _ => Nat.cast_nonneg _,fun _ => Nat.cast_nonneg _,?_,?_,?_,?_,?_⟩
  · unfold U four
    rw [← Nat.cast_sum,Fin.sum_univ_succ]
    simp only [degree,X,Fin.cases_zero,Fin.cases_succ,← Finset.mul_sum]
  · have h : (T:ℝ)*V.card ≤ ∑ i, (G.edges i (active p D (X i)) V : ℝ) := by
      exact_mod_cast G.over_edges (D := D) (T := T) X
    exact h.trans (sum_le_sum (fun i _ => hm i _ _))
  · have h : Y.card ≤ weight p D z + V.card := by
      rw [add_comm]
      exact card_union_le _ _
    exact_mod_cast h
  · intro i
    have h : U 32 i ≤ 4 * (G.edges i (active p 32 (X i)) Y : ℝ) := by
      unfold U
      exact_mod_cast G.large_edges hs hr margin zero i
    exact ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by rw [mul_comm]; exact h)).trans
      (hm i _ _)
  · intro i
    unfold U
    have h := Nat.mul_le_mul_left (degree b i) (charge hp (by norm_num : 4 ≤ 32) hD (X i))
    rw [mul_left_comm] at h
    exact_mod_cast h

end Net
end UnitaryQFT.Product.Cyclic
