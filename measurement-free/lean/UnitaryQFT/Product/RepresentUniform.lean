import UnitaryQFT.Product.RepresentTrial

/-! Average over a mask register without erasing the accepted
transcript. The address may contain any computed function of the
inputs and the mask. Only its diagonal matrix entries are used. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Shifts LinearQFT LinearQFT.Circuit Finset Matrix Encoding Cyclic.Modular
variable {A B J R : Type} [Reg A] [Reg B] [Reg J] [Reg R]
  [Fintype A] [Fintype B] [Fintype J] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq J] {g c r : ℕ}

private theorem word_average {f : A × Word r → B} (hf : Computes f c)
    {U : Sq (B × J)} (hu : Compiles U g) :
    ∃ V : Sq (A × J), Compiles V (g + 3*width B + 2*c + 3*r) ∧
      ∀ x i j, V (x,i) (x,j) = (∑ t, U (f (x,t),i) (f (x,t),j)) / 2^r := by
  let H := onRight (A × J) (wordHadamards r)
  have hh : Compiles H r := by simpa using Compiles.of_gate ((wordHadamards_gates r).right (A × J))
  have hc := (read_cost hf hu).view (Wiring.swapLast A J (Word r))
  have hb := ((hh.adjoint.mul hc).mul hh).hide
  rw [width_word,zeros_word] at hb
  refine ⟨_,hb.mono (by omega),?_⟩
  have he (j : Word r) : wordHadamards r j 0 = sc r := by
    simpa [mul_basis,plus] using congrFun (wordHadamards_apply r) j
  have hs : star (sc r) = sc r := by simp [sc]
  intro x i j
  rw [read_block,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,H,conjTranspose_apply,onRight_apply,he,
    apply_ite (star : ℂ → ℂ),hs,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
  rw [Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  change (∑ v, sc r * read f U ((x,v),i) ((x,t),j)) * sc r = _
  simp [read,mul_ite]
  rw [div_eq_mul_inv,← sc_mul]
  ring

theorem transcript_average {f : A × R → B} (hf : Computes f c)
    {U : Sq (B × J)} (hu : Compiles U g) :
    ∃ V : Sq (A × J), Compiles V (g + 3*width B + 2*c + 3*width R) ∧
      ∀ x i j, V (x,i) (x,j) = (∑ t, U (f (x,t),i) (f (x,t),j)) / Fintype.card R := by
  obtain ⟨e,he,_⟩ := word_wiring R
  have hh : Projection (fun z : A × Word (width R) => (z.1,e z.2)) :=
    projPair Projection.fst ((show Projection e from fun i => .inr (he i)).comp Projection.snd)
  obtain ⟨V,hV,hv⟩ := word_average (hf.pre hh) hu
  refine ⟨V,hV,fun x i j => ?_⟩
  have hr : Fintype.card R = 2^(width R) :=
    (Fintype.card_congr e.symm).trans (ZMod.card _)
  rw [hv,hr,Nat.cast_pow,Nat.cast_ofNat]
  exact congrArg (fun z => z / 2^width R)
    (Equiv.sum_comp e (fun t => U (f (x,t),i) (f (x,t),j)))


variable {C : Type} [Reg C] [Fintype C] [DecidableEq C] {b h : ℕ}

/-- Include the independent inner correction call before uncomputing
the mask. Its internal workspace is disjoint from the outer one. -/
theorem corrected_average {f : A × R → B} {d : A × R → C}
    (hf : Computes f c) (hd : Computes d b)
    {U : Sq (B × J)} {V : Sq C} (hu : Compiles U g) (hv : Compiles V h) :
    ∃ W : Sq (A × J), Compiles W (g+h + 3*(width B+width C) + 2*(c+b) + 3*width R) ∧
      ∀ x i j, W (x,i) (x,j) = (∑ t, U (f (x,t),i) (f (x,t),j) *
        V (d (x,t)) (d (x,t))) / Fintype.card R := by
  have hc : Compiles (onRight (B × J) V) h := (hv.left (B × J)).view (Wiring.comm _ _)
  have he := ((hu.left C).mul hc).view (Wiring.swapLast B C J)
  obtain ⟨W,hW,hw⟩ := transcript_average (hf.pair hd) he
  rw [width_prod] at hW
  refine ⟨W,hW,fun x i j => ?_⟩
  rw [hw]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  change (onLeft U C * onRight (B × J) V) ((f (x,t),i),d (x,t)) ((f (x,t),j),d (x,t)) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [onLeft_apply,onRight_apply,ite_mul,mul_ite]

end UnitaryQFT.Product.Represent
