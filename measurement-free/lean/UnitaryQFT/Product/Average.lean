import UnitaryQFT.Product.Calibrate
import UnitaryQFT.Encoding.Batch

/-! Average over the valid cyclic words using fair bits. Preparing a
word of r bits gives a factor 2⁻ʳ, even when some words are rejected.
Two calls of the address circuit surround a single call of the core. -/
noncomputable section
namespace UnitaryQFT.Product
open LinearQFT LinearQFT.Circuit Finset Matrix Shifts Encoding
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {g c r : ℕ}

theorem computed_pull {p : A → B} {U : Sq B} (hp : Computes p c) (hu : Compiles U g) :
    Compiles (pull p U) (g + 3*width B + 2*c) := by
  let W := move (write p)
  have hw : Compiles W (width B+c) := by
    simpa only [max_self] using Compiles.of_gate (copy_compute hp)
  have hr : Compiles (onRight A U) g := (hu.left A).view (Wiring.comm _ _)
  have he : zeroBlock (init A (zeros B)) (Wᴴ * onRight A U * W) = pull p U := by
    ext x y
    rw [read_block,move_col,← conjTranspose_conjTranspose (onRight A U),
      ← conjTranspose_mul,conjTranspose_apply,move_col,conjTranspose_apply,star_star,
      write_zero,write_zero,onRight_apply]
    by_cases h : x = y <;> simp [pull,h]
  rw [← he]
  exact ((hw.adjoint.mul hr).mul hw).hide.mono (by omega)

theorem fair_average {f : A × Word r → ℂ} (h : Compiles (diagonal f) g) :
    Compiles (diagonal (fun x => (∑ i, f (x,i)) / 2^r)) (g+3*r) := by
  let H := onRight A (wordHadamards r)
  have hh : Compiles H r := by simpa using Compiles.of_gate ((wordHadamards_gates r).right A)
  have hc := ((hh.adjoint.mul h).mul hh).hide
  rw [width_word,zeros_word] at hc
  have he (j : Word r) : wordHadamards r j 0 = sc r := by
    simpa [mul_basis,plus] using congrFun (wordHadamards_apply r) j
  have hs : star (sc r) = sc r := by simp [sc]
  convert hc.mono (by omega : r+g+r+r ≤ g+3*r) using 1
  ext x y
  rw [read_block,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [H, Matrix.mul_diagonal,conjTranspose_apply,onRight_apply,he,
    apply_ite (star : ℂ → ℂ),hs,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
  by_cases hxy : x = y
  · subst y
    simp only [if_true, diagonal_apply_eq, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv,← sc_mul]
    ring
  · simp [hxy,Ne.symm hxy]

private theorem reject :
    Compiles (Matrix.diagonal (fun b : Bool => if b then (0:ℂ) else 1)) 1 := by
  apply Compiles.of_aux (Reversible.cnot (P := 3)).gate (by simp [width_bool]) le_rfl
    (by decide)
  intro x y
  cases x <;> cases y <;> simp [move,zeros_bool]

private theorem flagged {U : Sq B} (hu : Compiles U g) :
    ∃ V : Sq (B × Bool), Compiles V (g+1) ∧
      ∀ z, V z z = if z.2 then 0 else U z.1 z.1 := by
  refine ⟨_,(hu.left Bool).mul ((reject.left B).view (Wiring.comm _ _)),?_⟩
  rintro ⟨b,i⟩
  change (onLeft U Bool * onRight B (diagonal (fun b : Bool => if b then (0:ℂ) else 1))) (b,i) (b,i) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases i <;> simp [onLeft_apply,onRight_apply,ite_mul,mul_ite]

variable {Ω : Type} [Fintype Ω]

def address (p : Word r → Option Ω) (a : A → Ω → B) (z : A × Word r) : B × Bool :=
  ((p z.2).elim (zeros B) (a z.1),(p z.2).isNone)

def averageCost (g c b r : ℕ) := g+1+3*(b+1)+2*c+3*r

theorem sampler {U : Sq B} (hu : Compiles U g)
    {p : Word r → Option Ω} (hp : ∀ F : Ω → ℂ, (∑ i, (p i).elim 0 F) = ∑ w, F w)
    {a : A → Ω → B} (ha : Computes (address p a) c) :
    Compiles (diagonal (fun x => (∑ w, U (a x w) (a x w)) / 2^r))
      (averageCost g c (width B) r) := by
  obtain ⟨V,hV,hv⟩ := flagged hu
  have hc := fair_average (computed_pull ha hV)
  unfold averageCost
  rw [width_prod,width_bool] at hc
  convert hc using 2
  funext x
  rw [← hp (fun w => U (a x w) (a x w))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases he : p i <;> simp [address,hv,he]

end UnitaryQFT.Product
