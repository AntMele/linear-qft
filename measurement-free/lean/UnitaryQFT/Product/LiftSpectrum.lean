import UnitaryQFT.Product.Mixing

/-! The Fourier decomposition of the cyclic lift, with the original
spectral bound needed only on centered vectors at frequency zero. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Complex
open scoped ComplexConjugate
variable {p b g : ℕ} [NeZero p] {I C : Type} [Fintype I]

def hat (x : ZMod p → ℝ) (k : ZMod p) :=
  ∑ j, ZMod.stdAddChar (j*k)*(x j : ℂ)

theorem parseval (x : ZMod p → ℝ) :
    ∑ k, ‖hat x k‖^2 = (p:ℝ)*∑ j, (x j)^2 := by
  have hc (z : ZMod p) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    have hu : ‖ZMod.stdAddChar z‖ = 1 := by simp [ZMod.stdAddChar_apply]
    apply mul_left_cancel₀ (show ZMod.stdAddChar z ≠ 0 from norm_ne_zero_iff.mp (by rw [hu]; norm_num))
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  have hs (j l : ZMod p) :
      ∑ k : ZMod p, ZMod.stdAddChar (j*k) * (x j:ℂ) *
        (ZMod.stdAddChar (-(l*k)) * (x l:ℂ)) =
        if j = l then p*(x j:ℂ)^2 else 0 := by
    have hh (t : ZMod p) : ∑ i, ZMod.stdAddChar (t*i) = if t=0 then (p:ℂ) else 0 := by
      split_ifs with h
      · simp [h,ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
    have h (k : ZMod p) : ZMod.stdAddChar (j*k) * (x j:ℂ) *
        (ZMod.stdAddChar (-(l*k)) * (x l:ℂ)) =
        ZMod.stdAddChar ((j-l)*k) * ((x j:ℂ)*x l) := by
      rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    simp_rw [h]
    rw [← sum_mul,hh]; simp only [sub_eq_zero]
    split_ifs with he
    · subst l; ring
    · simp
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,ofReal_pow,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  simp only [hat,map_sum,map_mul,hc,conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have ht (i k : ZMod p) := mul_comm (ZMod.stdAddChar (-(i*k)) * (x i:ℂ)) (ZMod.stdAddChar (j*k) * (x j:ℂ))
  simp_rw [ht,hs]
  simp

def mode (G : Net p b I C) (i : Fin 5) (k : ZMod p) (x : I → ℂ) (v : I) :=
  ∑ j : Fin (degree b i), ZMod.stdAddChar (-(G.shift ⟨i,j⟩ v * k)) * x (G.src ⟨i,j⟩ v)

omit [Fintype I] in
theorem mode_apply (G : Net p b I C) (i : Fin 5) (k : ZMod p) (x : I × ZMod p → ℝ) (v : I) :
    hat (fun j => G.act i x (v,j)) k =
      G.mode i k (fun u => hat (fun j => x (u,j)) k) v := by
  simp only [hat,act,mode,lift,Equiv.coe_fn_mk,ofReal_sum,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply Fintype.sum_equiv (Equiv.addRight (G.shift ⟨i,j⟩ v))
  intro z
  simp only [Equiv.coe_addRight,← mul_assoc,← AddChar.map_add_eq_mul,add_mul]
  ring_nf

theorem modes_sum (x : I × ZMod p → ℝ) :
    ∑ k, ∑ v, ‖hat (fun j => x (v,j)) k‖^2 = (p:ℝ)*∑ u, x u ^ 2 := by
  rw [sum_comm,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun v _ => parseval (fun j => x (v,j))

theorem spectral_of_modes (G : Net p b I C)
    (h : ∀ i k (y : I → ℂ), (k = 0 → ∑ u, y u = 0) →
      ∑ v, ‖G.mode i k y v‖^2 ≤ (g:ℝ)^2*degree b i * ∑ v, ‖y v‖^2) :
    G.spectral g := by
  intro i x hx
  have he (k : ZMod p) :
      ∑ v, ‖hat (fun j => G.act i x (v,j)) k‖^2 ≤
        (g:ℝ)^2*degree b i * ∑ v, ‖hat (fun j => x (v,j)) k‖^2 := by
    simp_rw [G.mode_apply]
    apply h
    rintro rfl
    have hh := congrArg Complex.ofReal hx
    rw [Fintype.sum_prod_type] at hh
    simpa [hat] using hh
  have hh := sum_le_sum (s := univ) (fun k _ => he k)
  rw [← Finset.mul_sum,modes_sum,modes_sum,mul_left_comm _ (p:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast NeZero.pos p)

end UnitaryQFT.Product.Cyclic.Net
