import UnitaryQFT.Product.Represent
import UnitaryQFT.Product.Autocorrelation

/-! Appendix G.3. Computing and erasing a pair of addresses leaves a
shared transcript register available for interference. The forward
and adjoint calls have independent internal workspaces. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding
open scoped ComplexConjugate
variable {A B J : Type} [Reg A] [Reg B] [Reg J] [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq J] {g c d : ℕ}

def read (f : A → B) (U : Sq (B × J)) : Sq (A × J) :=
  fun x y => if x.1 = y.1 then U (f x.1,x.2) (f y.1,y.2) else 0

theorem read_cost {f : A → B} (hf : Computes f c) {U : Sq (B × J)} (hu : Compiles U g) :
    Compiles (read f U) (g + 3*width B + 2*c) := by
  let W := move (write (fun z : A × J => f z.1))
  have hw : Compiles W (width B+c) := by
    simpa only [max_self] using Compiles.of_gate (copy_compute (hf.pre (Projection.fst (B:=J))))
  let e := (Equiv.prodAssoc A J B).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm J B))
  have hwe : Wiring e := (Wiring.assoc _ _ _).trans ((Wiring.refl _).prod (Wiring.comm _ _))
  have hr : Compiles (onRight A U) g := (hu.left A).view (Wiring.comm _ _)
  let V := (onRight A U).submatrix e e
  have he : zeroBlock (init (A × J) (zeros B)) (Wᴴ * V * W) = read f U := by
    ext x y
    rw [read_block,move_col,← conjTranspose_conjTranspose V,← conjTranspose_mul,
      conjTranspose_apply,move_col,conjTranspose_apply,star_star,write_zero,write_zero]
    change onRight A U (x.1,f x.1,x.2) (y.1,f y.1,y.2) = _
    rw [onRight_apply]
    rfl
  rw [← he]
  exact ((hw.adjoint.mul (hr.view hwe)).mul hw).hide.mono (by omega)

theorem shared_cost {f h : A → B} (hf : Computes f c) (hh : Computes h d)
    {U : Sq (B × J)} (hu : Compiles U g) :
    Compiles (diagonal (fun x => ∑ j : J, U (f x,j) (f x,zeros J) *
      conj (U (h x,j) (h x,zeros J)))) (2*g + 6*width B + 2*(c+d) + width J) := by
  have hc := ((read_cost hh hu).adjoint.mul (read_cost hf hu)).hide
  convert hc.mono (by omega : _ ≤ 2*g + 6*width B + 2*(c+d) + width J) using 1
  ext x y
  rw [read_block,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [read,conjTranspose_apply,apply_ite (star : ℂ → ℂ),star_zero,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    mem_univ,if_true]
  by_cases hxy : x = y
  · subst y
    simp [mul_comm]
  · simp [hxy,Ne.symm hxy]

theorem uniform_cost {f : A × B → ℂ} (h : Compiles (diagonal f) g) :
    Compiles (diagonal (fun x => (∑ i, f (x,i)) / Fintype.card B)) (g+3*width B) := by
  obtain ⟨e,he,_⟩ := word_wiring B
  have hc := h.view ((Wiring.refl A).prod he)
  have he' : (diagonal f).submatrix (Equiv.prodCongr (Equiv.refl A) e)
      (Equiv.prodCongr (Equiv.refl A) e) = diagonal (fun z : A × Word (width B) => f (z.1,e z.2)) := by
    ext i j
    simp only [submatrix_apply,diagonal_apply,Equiv.apply_eq_iff_eq]
    rfl
  rw [he'] at hc
  convert fair_average hc using 2
  funext x
  have hb : Fintype.card B = 2^(width B) :=
    (Fintype.card_congr e.symm).trans (ZMod.card _)
  rw [hb,Nat.cast_pow,Nat.cast_ofNat]
  exact congrArg (fun z => z / 2^width B) (Equiv.sum_comp e (fun b => f (x,b))).symm

end UnitaryQFT.Product.Represent
