import UnitaryQFT.Bootstrap.Fourier
import UnitaryQFT.Recenter.Generate

/-! Starting with a single product circuit, generate the second seed and all three inverse-power tables. The same choice of the subword width pays for the second seed, including its search. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Exact.Run
variable {s n C D L p : ℕ}

structure ProductList where
  width : ℕ
  gates : List (Gate width)

def ProductList.Fits (X : ProductList) (s B : ℕ) : Prop :=
  2*s ≤ X.width ∧ X.width ≤ B*s ∧ X.gates.length ≤ B*s ∧
  ∀ x y, ‖Seed.diagonal s X.gates x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s

def join (X : ProductList) (u : Source s) : Lists s :=
  ⟨X.width,u.workBits,0,X.gates,u.gates⟩

theorem join_valid {X : ProductList} {u : Source s} {B : ℕ}
    (h : X.Fits s B) (k : Fits D u) (hb : B ≤ C) (hd : D ≤ C) :
    (join X u).Valid C :=
  ⟨h.1,h.2.1.trans (Nat.mul_le_mul_right _ hb),h.2.2.1.trans (Nat.mul_le_mul_right _ hb),
    h.2.2.2,k.1.trans (Nat.mul_le_mul_right _ hd),k.2.1.trans (Nat.mul_le_mul_right _ hd),k.2.2⟩

theorem side_budget (h : L ≤ C) (hp : 2*divisor (Seed.exponent C) ≤ p+1) :
    1 ≤ side C p ∧ 2^(L*side C p) ≤ 2^p := by
  obtain ⟨hs,hb,_⟩ := subword_bounds hp
  have hc : L+1 ≤ divisor (Seed.exponent C) := by unfold divisor Seed.exponent;omega
  have ht := (Nat.mul_le_mul_right _ hc).trans hb
  rw [add_mul,one_mul] at ht
  unfold side
  exact ⟨by omega,Nat.pow_le_pow_right (by decide) (by omega)⟩

structure Pair (s : ℕ) where
  circuits : Lists s
  output : Recenter.Output s

def runTables (A C j p : ℕ) (X : ProductList) : Charged (Pair (side C p)) :=
  let v := make A (side C p)
  let l := join X v.out
  let r := Recenter.generate C j p l
  ⟨⟨l,r.out⟩,v.cost+r.cost⟩

theorem from_product (B : ℕ) :
    ∃ A C j K N : ℕ, B ≤ C ∧ ∀ p ≥ N, ∀ X : ProductList, X.Fits (side C p) B →
      let r := runTables A C j p X
      r.cost ≤ K * quasi 18 (2^p) ∧ r.out.circuits.Valid C ∧
      r.out.circuits = join X (make A (side C p)).out ∧
      Recenter.Verified C j p r.out.circuits r.out.output := by
  obtain ⟨A,D,L,h⟩ := fourier
  let C := B+D+L
  obtain ⟨j,K,N,ht⟩ := Recenter.from_lists C
  have hb : B ≤ C := by unfold C;omega
  refine ⟨A,C,j,K+1,N+2*divisor (Seed.exponent C),hb,fun p hp X hx => ?_⟩
  have hv : L ≤ C := by unfold C;omega
  obtain ⟨hs,hp'⟩ := side_budget hv (p:=p) (by omega)
  obtain ⟨hc,hu⟩ := h (side C p) hs
  have hl := join_valid hx hu hb (by unfold C;omega)
  have he := ht (by omega : N ≤ p) _ hl
  have hq : 2^p ≤ quasi 18 (2^p) := Nat.le_mul_of_pos_right _ (pow_pos (digits_pos (by positivity)) _)
  rw [Nat.succ_mul,add_comm]
  exact ⟨Nat.add_le_add (hc.trans (hp'.trans hq)) he.1,hl,rfl,he.2⟩

end UnitaryQFT.Preprocessing.Bootstrap
