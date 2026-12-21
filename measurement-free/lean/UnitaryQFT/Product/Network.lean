import UnitaryQFT.Product.Active

/-! A cyclic graph represented as a union of perfect matchings.
An edge has a shift and two subsets specifying its binary columns.
We index positions by receivers, so source maps are inverse matchings. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix
open scoped Classical
variable {M p b D R : ℕ} [NeZero p] {I C : Type}

def degree (b : ℕ) : Fin 5 → ℕ := Fin.cases (b^2) (fun _ => b)
abbrev Ports (b : ℕ) := Σ i : Fin 5, Fin (degree b i)

structure Net (p b : ℕ) (I C : Type) where
  src : Ports b → Equiv.Perm I
  shift : Ports b → I → ZMod p
  alpha : Ports b → I → Finset C
  beta : Ports b → I → Finset C

def block (x : Grid M (I × C)) (u : I × ZMod p) (c : C) := rot u.2 (x (u.1,c))

namespace Net
variable (G : Net p b I C)

def lift (e : Ports b) : Equiv.Perm (I × ZMod p) where
  toFun v := (G.src e v.1,v.2 + G.shift e v.1)
  invFun u := ((G.src e).symm u.1,u.2 - G.shift e ((G.src e).symm u.1))
  left_inv v := by simp
  right_inv u := by simp

def scalar (e : Ports b) (v : I × ZMod p) (t : C → ZMod M) :=
  ∑ c ∈ G.alpha e v.1, t c

def arrival (x : Fin 5 → Grid M (I × C)) (v : I × ZMod p) (e : Ports b) :=
  G.scalar e v (block (x e.1) (G.lift e v))

def collect (v : I × ZMod p) (a : Ports b → ZMod M) (c : C) :=
  ∑ e, if c ∈ G.beta e v.1 then a e else 0

def entry (e : Ports b) (v u : I × C) : ZMod M :=
  if v.2 ∈ G.beta e v.1 ∧ u.1 = G.src e v.1 ∧ u.2 ∈ G.alpha e v.1
  then 2^(G.shift e v.1).val else 0

def part (i : Fin 5) : Matrix (I × C) (I × C) (ZMod M) :=
  Matrix.of fun v u => ∑ j : Fin (degree b i), G.entry ⟨i,j⟩ v u

def small : Matrix (I × C) (Fin 4 × (I × C)) (ZMod M) :=
  Matrix.of fun v u => G.part u.1.succ v u.2

variable [Fintype I] [Fintype C]

theorem entry_dot (hp : M+1 = 2^p) (v : I × ZMod p) (c : C)
    (x : Fin 5 → Grid M (I × C)) (e : Ports b) :
    rot v.2 (∑ u, G.entry e (v.1,c) u * x e.1 u) =
      if c ∈ G.beta e v.1 then G.arrival x v e else 0 := by
  by_cases h : c ∈ G.beta e v.1
  · rw [if_pos h,Fintype.sum_prod_type]
    simp only [entry,h,true_and,ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,ite_true]
    simp only [arrival,scalar,block,lift,Equiv.coe_fn_mk,rot_add hp]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,rot,Finset.mul_sum]
  · simp [entry,h,rot]

theorem receives (hp : M+1 = 2^p) (v : I × ZMod p) (c : C)
    (x : Grid M (I × C)) (q : Grid M (Fin 4 × (I × C))) :
    block (G.part 0 *ᵥ x + G.small *ᵥ q) v c =
      G.collect v (G.arrival (Fin.cases x (fun i z => q (i,z))) v) c := by
  let X : Fin 5 → Grid M (I × C) := Fin.cases x (fun i z => q (i,z))
  have he (i : Fin 5) : rot v.2 ((G.part i *ᵥ X i) (v.1,c)) =
      ∑ j : Fin (degree b i),
        if c ∈ G.beta ⟨i,j⟩ v.1 then G.arrival X v ⟨i,j⟩ else 0 := by
    simp only [mulVec,dotProduct,part,of_apply,Finset.sum_mul]
    rw [sum_comm]
    unfold rot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => G.entry_dot hp v c X ⟨i,j⟩
  change _ = G.collect v (G.arrival X v) c
  rw [collect,Fintype.sum_sigma]
  simp_rw [← he]
  rw [Fin.sum_univ_succ]
  simp only [block,X,Fin.cases_zero,Fin.cases_succ,Pi.add_apply,rot,mul_add,← Finset.mul_sum]
  congr 2
  simp only [mulVec,dotProduct,small,of_apply,Fintype.sum_prod_type]

end Net
end UnitaryQFT.Product.Cyclic
