import UnitaryQFT.Precision.Statistic
import UnitaryQFT.Bounds.ControlledLower

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Express the one-qubit test directly on the data register. This
lets us compare its probability with either notion of approximation. -/

variable {A B : Type} [Reg A] [Reg B]

structure Probe (A : Type) [Reg A] where
  wire : Pos A
  flip : A → A
  change : ∀ x, atBit (flip x) wire = !(atBit x wire)
  fixed : ∀ x j, j ≠ wire → atBit (flip x) j = atBit x j

namespace Probe

variable (p : Probe A)

theorem twice : Function.Involutive p.flip := by
  intro x; apply bit_ext; intro j
  by_cases e : j = p.wire
  · rw [e,p.change,p.change,Bool.not_not]
  · rw [p.fixed _ _ e,p.fixed _ _ e]

def left (B : Type) [Reg B] : Probe (A × B) where
  wire := .inl p.wire
  flip x := (p.flip x.1,x.2)
  change x := p.change x.1
  fixed x j h := by
    cases j with
    | inl i => exact p.fixed x.1 i (fun he => h (congrArg Sum.inl he))
    | inr i => rfl

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The normalized observable takes a basis state to its bit flip
with a phase depending on the original value of the bit. -/
def op : Sq A := Matrix.of fun y x => if y = p.flip x then coeff (atBit x p.wire) else 0

theorem action (v : Ket A) (x : A) :
    (p.op *ᵥ v) (p.flip x) = coeff (atBit x p.wire) * v x := by
  simp [op,mulVec,dotProduct,p.twice.injective.eq_iff]

theorem iso : IsIso p.op := by
  intro v
  apply len_eq_of_sq
  rw [len_sq,len_sq,← Equiv.sum_comp (p.twice.toPerm _) (fun x => ‖(p.op *ᵥ v) x‖^2)]
  apply sum_congr rfl
  intro x _
  change ‖(p.op *ᵥ v) (p.flip x)‖^2 = _
  rw [p.action,norm_mul,coeff_norm,one_mul]

theorem matrix_element (v : Ket A) :
    star v ⬝ᵥ (p.op *ᵥ v) =
      ∑ x, conj (v (p.flip x)) * v x * coeff (atBit x p.wire) := by
  rw [dotProduct,← Equiv.sum_comp (p.twice.toPerm _) (fun y => star v y * (p.op *ᵥ v) y)]
  exact sum_congr rfl fun x _ => by
    change conj (v (p.flip x)) * (p.op *ᵥ v) (p.flip x) = _
    rw [p.action]; ring

theorem eigen {v : Ket A} (h : ∀ x, v (p.flip x) = coeff (atBit x p.wire) * v x) :
    p.op *ᵥ v = v := by
  funext y
  obtain ⟨x,rfl⟩ := p.twice.surjective y
  exact (p.action v x).trans (h x).symm

omit [Fintype A] [Fintype B] in
theorem left_op : (p.left B).op = onLeft p.op B := by
  ext ⟨y,r⟩ ⟨x,q⟩
  rw [onLeft_apply]
  change (if (y,r) = (p.flip x,q) then coeff (atBit x p.wire) else 0) = _
  simp only [Prod.mk.injEq,op,Matrix.of_apply]
  split_ifs <;> first | rfl | tauto

end Probe

variable {C : Type} [Fintype C] {R : Sq C}

/-- Failure probability, expressed in terms of the normalized observable. -/
def loss (R : Sq C) (ψ : Ket C) : ℝ := (1 - (star ψ ⬝ᵥ (R *ᵥ ψ)).re) / 2

theorem loss_sq (hr : IsIso R) {ψ : Ket C} (hψ : len ψ = 1) :
    4 * loss R ψ = len (ψ - R *ᵥ ψ)^2 := by
  have hh := len_sq_complex (ψ - R *ᵥ ψ)
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    ←len_sq_complex,←len_sq_complex,hr,hψ,star_dotProduct (R *ᵥ ψ) ψ] at hh
  have he := congrArg Complex.re hh
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at he
  simp only [Complex.ofReal_one,one_pow,Complex.sub_re,Complex.one_re,
    Complex.star_def,Complex.conj_re] at he
  unfold loss; linarith

theorem loss_joint (hr : IsIso R) {ψ φ : Ket C} (hψ : len ψ = 1)
    (hφ : R *ᵥ φ = φ) : loss R ψ ≤ len (ψ-φ)^2 := by
  have h : len (ψ - R *ᵥ ψ) ≤ 2 * len (ψ-φ) := by
    refine (len_sub_triangle ψ φ _).trans ?_
    have he : len (φ - R *ᵥ ψ) = len (ψ-φ) := by
      rw [←hφ,←mulVec_sub,hr,hφ]
      unfold len; simp only [WithLp.toLp_sub]; exact norm_sub_rev (WithLp.toLp 2 φ : EuclideanSpace ℂ C) (WithLp.toLp 2 ψ)
    rw [he,two_mul]
  have hsq := pow_le_pow_left₀ (len_nonneg _) h 2
  rw [← loss_sq hr hψ,mul_pow] at hsq
  linarith

theorem test_pure (R : Sq C) (ψ : Ket C) :
    (R * pureState ψ).trace = star ψ ⬝ᵥ (R *ᵥ ψ) := by
  rw [pureState,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Reg A] [Reg B] in
theorem test_discard (U : Sq A) (ψ : Ket (A × B)) :
    (U * (readRight A B).act (pureState ψ)).trace = star ψ ⬝ᵥ (onLeft U B *ᵥ ψ) := by
  have he (r : B) : (readRight A B).K r *ᵥ ψ = fun x => ψ (x,r) := by
    funext x; simp [readRight,mulVec,dotProduct]
  rw [Process.act,Matrix.mul_sum,trace_sum]
  change (∑ r : B, (U * ((readRight A B).K r * pureState ψ * ((readRight A B).K r)ᴴ)).trace) = _
  simp only [pure_evolve,test_pure,he,dotProduct,Pi.star_apply,Fintype.sum_prod_type,onLeft_mulVec]
  rw [sum_comm]

omit [Reg A] [Reg B] in
theorem loss_diamond {U : Sq A} (hu : IsIso U) {ψ : Ket (A × B)} {φ : Ket A}
    (huφ : U *ᵥ φ = φ) (hφ : len φ = 1) {δ : ℝ}
    (hd : TraceLE ((readRight A B).act (pureState ψ) - pureState φ) δ) :
    loss (onLeft U B) ψ ≤ δ/2 := by
  have h := (Complex.abs_re_le_norm _).trans (hd _ hu.op)
  rw [Matrix.mul_sub,trace_sub,test_discard,test_pure,huφ,← len_sq_complex,hφ,
    Complex.ofReal_one,one_pow,Complex.sub_re,Complex.one_re] at h
  rw [abs_sub_comm] at h
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans h) (by norm_num)

end UnitaryQFT.Precision
