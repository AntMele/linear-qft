import UnitaryQFT.Synthesis.ScalarTwirl
import UnitaryQFT.Fourier.Retained

/-!
Amplify the subwords separately while keeping the two phase layers batched.
After these amplifications the scalar is γ^r, with γ close to one. A
single high-precision calibration suffices to remove the remaining scalar.
All bounds below concern existence of finite circuits.
-/

noncomputable section
namespace UnitaryQFT.Twirl
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {P r d g w l : ℕ} {δ : ℝ} {X : Sq (Word P)}

/-- Make the ideal array accessible with one work register per word.
The implementation approximates that array as a whole. -/
theorem packed_batch (hx : Compiles X g) (hd : ApproxBlock (productLayer P r) d δ) :
    ∃ b ≤ g + 2*P, ∃ U : Sq (Word P × Word b),
      IsIso U ∧ zeroBlock (init (Word P) 0) U = overlap X • qft P ∧
      ApproxBlock (copies r U) (r*(g + 88*P + 2) + g + 2*d + 2) (2*δ) := by
  obtain ⟨k,hk,V,hV,rfl⟩ := hx
  obtain ⟨e,he,hz⟩ := word_wiring (Word k × Shift P)
  have he' := ((Wiring.refl (Word P)).prod he).trans (Wiring.assoc _ _ _).symm
  let W := coherent (Taylor.sandwich (full P) V)
  have hW : IsIso W := by
    have hm := ((mix_gates P).right (Word P × Word k))
    exact (hm.adjoint.iso.mul (multiplex_iso (Taylor.sandwich_iso _ hV.iso))).mul hm.iso
  let f := ((Equiv.refl (Word P)).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm
  refine ⟨width (Word k × Shift P),by simp only [width_prod, width_word]; omega,
    _,hW.coords f f,?_,?_⟩
  · have hb := one_block V
    rw [zeros_word] at hb
    rw [← hb]
    ext x y
    rw [read_block, submatrix_apply, read_block, read_block]
    change W ((x,(e 0).1),(e 0).2) ((y,(e 0).1),(e 0).2) = _
    rw [hz,zeros_prod,zeros_word]
  · rw [copies_view]
    exact (coherent_batch hV hd).view (Wiring.array he')

/-- All first reflections run in parallel, and so do all second
reflections. Each of the three calls to the array contributes δ. -/
theorem amplify_batch {U : Sq (Word P × Word w)} (hu : IsIso U)
    (h : ApproxBlock (copies r U) g δ) :
    ApproxBlock (copies r (amplify (init (Word P) (0 : Word w)) U))
      (3*g + r*(300*(w+1)) + 2*(w+3)) (3*δ) := by
  obtain ⟨hf,hs⟩ := reflection_cost (Word P) w
  have h₁ := h.mul (copies_cost hf r) (iso_op_le (copies_iso r hf.iso))
  have h₂ := h₁.mul h.adjoint (iso_op_le (adj_iso (copies_iso r hu)))
  have h₃ := h₂.mul (copies_cost hs r) (iso_op_le (copies_iso r hs.iso))
  have h₄ := h₃.mul h (iso_op_le (copies_iso r hu))
  rw [← copies_adjoint, ← copies_mul, ← copies_mul, ← copies_mul, ← copies_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul] at h₄
  exact h₄.mono (by
    simp only [Nat.mul_left_comm r 100,Nat.mul_left_comm r 200,Nat.mul_left_comm r 300]
    omega) (by linarith)

def gamma (z : ℂ) : ℂ := 3*z - 4*(z*conj z*z)

theorem scalar_image {A : Type} [Fintype A] [DecidableEq A] {F : Sq A}
    (hF : IsIso F) (z : ℂ) : cubic (z • F) = gamma z • F := by
  simp only [gamma,cubic,conjTranspose_smul,Complex.star_def,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,hF.gram,Matrix.mul_one]
  module

theorem scalar_error {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖gamma z - 1‖ ≤ 10 * ‖z - (2:ℂ)⁻¹‖ := by
  let E := (1 : Sq Unit)
  have hn (a : ℂ) : ‖a • E‖ = ‖a‖ := by rw [norm_smul, show ‖E‖ = 1 from norm_one, mul_one]
  have h := cubic_error ((hn z).le.trans hz)
    ((hn (2:ℂ)⁻¹).le.trans (by norm_num))
  have he : IsIso E := iso_one
  rw [scalar_image he, cubic_half he, ← sub_smul, hn] at h
  have eq : gamma z • E - E = (gamma z - 1) • E := by rw [sub_smul, one_smul]
  rw [eq,hn] at h
  exact h

theorem overlap_contract (hx : Compiles X g) : ‖overlap X‖ ≤ 1 := by
  have hn : Near X 0 1 := (operator_error_iff _ _ zero_le_one).mpr (by simpa using hx.contract)
  simpa [overlap] using trace_stability (qft_iso P) hn

theorem overlap_smul (c : ℂ) (X : Sq (Word P)) : overlap (c • X) = c * overlap X := by
  rw [overlap,overlap,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]


/-- Exact scalar multiples of the core give exact scalar multiples of
its normalized trace. We use the same scalar register for every copy. -/
theorem rescale_core (hx : Compiles X g) {c : ℂ} (hc : ‖c‖ ≤ 1) (l : ℕ) :
    ∃ h : ℂ, ‖h-c‖ ≤ 1/(2:ℝ)^l ∧ Compiles (h • X) (1206*(l+7)+g) := by
  obtain ⟨H,hH,hh⟩ := scalar_register l hc
  obtain ⟨w,hw,U,hU,rfl⟩ := hx
  obtain ⟨V,hV,e⟩ := rescale_by_register hU hH
  exact ⟨H 0 0,hh,_,by omega,V,hV.mono le_rfl (by omega),e⟩

def amplifiedCost (P r g d l : ℕ) :=
  let G := 1206*(l+7)+g
  r*(304*G+866*P+306)+5*G+4*P+6*d+12

/-- Apply the local cubic to each subword with one pair of reflections
per core. The phase circuits remain batched on each of the three calls. -/
theorem parallel_gamma (hx : Compiles X g) (hβ : 1/2 ≤ ‖overlap X‖)
    (hd : ApproxBlock (productLayer P r) d δ) (l : ℕ) :
    ∃ γ : ℂ, ‖γ - 1‖ ≤ 10/(2:ℝ)^l ∧
      ApproxBlock (γ^r • copies r (qft P)) (amplifiedCost P r g d l) (6*δ) := by
  obtain ⟨hc,he⟩ := half_reciprocal hβ
  obtain ⟨h,hh,hy⟩ := rescale_core hx hc l
  let β := overlap (h • X)
  refine ⟨gamma β, ?_, ?_⟩
  · have hb : ‖β - (2:ℂ)⁻¹‖ ≤ 1/(2:ℝ)^l := by
      rw [← he, show β = h * overlap X from overlap_smul _ _, ← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (overlap_contract hx)).trans hh
    exact (scalar_error (overlap_contract hy)).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring))
  obtain ⟨b,hb,U,hU,hu,hA⟩ := packed_batch hy hd
  have ha := copies_hide (amplify_batch hU hA)
  have hcub : zeroBlock (init (Word P) (0 : Word b))
      (amplify (init (Word P) (0 : Word b)) U) = gamma β • qft P := by
    refine (amplify_cubic (init_iso _) hU).trans ?_
    change cubic (zeroBlock (init (Word P) 0) U) = _
    rw [hu,scalar_image (qft_iso _)]
  rw [zeros_word, width_word, hcub, copies_smul] at ha
  exact ha.mono (by unfold amplifiedCost; nlinarith [Nat.mul_le_mul_left r hb]) (by linarith)

theorem power_lower {γ : ℂ} (hγ : ‖γ - 1‖ ≤ 10/(2:ℝ)^l)
    (hr : 20 * r ≤ (2:ℕ)^l) : 1/2 ≤ ‖γ^r‖ := by
  have h : ‖γ‖ - 1 ≥ -(10/(2:ℝ)^l) := by
    have hh := norm_sub_norm_le (1:ℂ) γ
    rw [norm_one, norm_sub_rev] at hh
    linarith
  have hr' : 20 * (r:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast hr
  have h₁ : (r:ℝ) * (10/(2:ℝ)^l) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h₂ := one_add_mul_le_pow (show (-2:ℝ) ≤ ‖γ‖ - 1 by linarith [norm_nonneg γ]) r
  rw [show 1+(‖γ‖-1) = ‖γ‖ by ring, ← norm_pow] at h₂
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)]


def finalCost (g t : ℕ) := 303*(1206*(t+7)+g)+300

/-- In a block estimate the cubic has linear error. The square-root
loss is needed only for a joint estimate on all output wires. -/
theorem remove_factor {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {F : Sq A} {z : ℂ} (hF : IsIso F) (hz : 1/2 ≤ ‖z‖)
    (h : ApproxBlock (z • F) g δ) (t : ℕ) :
    ApproxBlock F (finalCost g t) (10*(1/(2:ℝ)^t+δ)) := by
  obtain ⟨hc,he⟩ := half_reciprocal hz
  have ha := h.scale hc t
  rw [smul_smul,he] at ha
  obtain ⟨_,⟨b,hb,U,hU,rfl⟩,hu⟩ := ha
  refine ⟨_,⟨b,by unfold finalCost;omega,_,(amplification_cost hU).mono
    (by unfold finalCost; omega) (by unfold finalCost; omega),rfl⟩,?_⟩
  have hnorm : ‖(2:ℂ)⁻¹ • F‖ ≤ 1/2 := by norm_num [norm_smul]; linarith [iso_op_le hF]
  rw [amplify_cubic (init_iso _) hU.iso]
  change ‖cubic (zeroBlock (init A 0) U) - F‖ ≤ _
  have hb' := cubic_error (zeroBlock_contract (init_iso (0:Word b)) hU.iso) hnorm
  rw [cubic_half hF] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

/-- The subword layer with its full scalar removed. Take l logarithmic
in the number of copies and pay for t bits of precision only once. -/
theorem parallel_calibrated (hx : Compiles X g) (hβ : 1/2 ≤ ‖overlap X‖)
    (hd : ApproxBlock (productLayer P r) d δ) (hr : 20 * r ≤ (2:ℕ)^l) (t : ℕ) :
    ApproxBlock (copies r (qft P))
      (finalCost (amplifiedCost P r g d l) t) (10*(1/(2:ℝ)^t + 6*δ)) := by
  obtain ⟨γ,hγ,ha⟩ := parallel_gamma hx hβ hd l
  exact remove_factor (copies_iso r (qft_iso _)) (power_lower hγ hr) ha t

end UnitaryQFT.Twirl
