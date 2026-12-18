import LinearQFT.Quantum.Ancilla
import LinearQFT.Fourier.Digits

/-!
The Fourier Choi basis of Section IV. The two labels are ordered (u,v).
The phase is xy − vx + uy modulo 2^p. The zero label is the ideal resource.
-/

noncomputable section
namespace LinearQFT.Resource
open Matrix Finset
open scoped ComplexConjugate

abbrev Pair (p : ℕ) := Word p × Word p
abbrev Label (p : ℕ) := Word p × Word p
def invM (p : ℕ) : ℂ := ((2:ℂ)^p)⁻¹

variable {p : ℕ}

@[simp] theorem conj_invM (p : ℕ) : conj (invM p) = invM p := by rw [invM, map_inv₀, map_pow, map_ofNat]
@[simp] theorem norm_invM (p : ℕ) : ‖invM p‖ = ((2:ℝ)^p)⁻¹ := by simp [invM]

def twist (z : Pair p) := χ (z.1 * z.2)
def osc (l : Label p) (z : Pair p) := χ (l.1 * z.2 - l.2 * z.1)
def labeled (l : Label p) : Ket (Pair p) := fun z => invM p * χ
  (z.1 * z.2 - l.2 * z.1 + l.1 * z.2)
def choi (p : ℕ) : Ket (Pair p) := labeled (0 : Label p)

@[simp] theorem norm_twist (z : Pair p) : ‖twist z‖ = 1 := norm_χ _
@[simp] theorem norm_osc (l : Label p) (z : Pair p) : ‖osc l z‖ = 1 := norm_χ _
@[simp] theorem norm_labeled (l : Label p) (z : Pair p) :
    ‖labeled l z‖ = ((2:ℝ)^p)⁻¹ := by simp [labeled]

theorem choi_apply (x y : Word p) : choi p (x,y) = invM p * χ (x*y) := by
  simp [choi, labeled]

theorem labeled_eq (l : Label p) (z : Pair p) :
    labeled l z = twist z * (invM p * osc l z) := by
  unfold labeled twist osc
  rw [← mul_assoc, mul_comm _ (invM p), mul_assoc, ← χ_add]
  congr 2
  ring

theorem osc_sub (l l' : Label p) (z : Pair p) :
    osc (l'-l) z = conj (osc l z) * osc l' z := by
  unfold osc
  rw [mul_comm (conj _), ← χ_sub]
  simp only [Prod.fst_sub, Prod.snd_sub]
  congr 1
  ring

theorem osc_sum (l : Label p) :
    ∑ z, osc l z = if l = 0 then (2:ℂ)^p * 2^p else 0 := by
  rcases l with ⟨u,v⟩
  have he (x y : Word p) : osc (u,v) (x,y) = χ ((-v)*x) * χ (u*y) := by
    rw [osc, ← χ_add]
    simp [sub_eq_add_neg, add_comm]
  rw [Fintype.sum_prod_type]
  simp only [he, ← Finset.mul_sum, ← Finset.sum_mul, χ_orth, neg_eq_zero]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [hu, hv, Prod.ext_iff]

theorem label_norm (l : Label p) : len (labeled l) = 1 := by
  have h : len (labeled l) ^ 2 = 1 := by
    simp [len_sq, Pair, Fintype.card_prod]
    field_simp
  nlinarith [len_nonneg (labeled l)]

@[simp] theorem choi_norm (p : ℕ) : len (choi p) = 1 := label_norm _

/-- Two-dimensional Fourier kernel before multiplying by the fixed twist. -/
def kernel (p : ℕ) : Op (Label p) (Pair p) := of fun z l => invM p * osc l z
def frame (p : ℕ) : Op (Label p) (Pair p) := of fun z l => labeled l z

theorem kernel_gram (p : ℕ) : (kernel p)ᴴ * kernel p = 1 := by
  ext i j
  have he (z : Pair p) :
      conj (invM p * osc i z) * (invM p * osc j z) =
      (invM p * invM p) * osc (j-i) z := by
    rw [map_mul, conj_invM, osc_sub]
    ring
  simp only [Matrix.mul_apply, conjTranspose_apply, kernel, of_apply, Complex.star_def,
    he, ← Finset.mul_sum, osc_sum, sub_eq_zero, Matrix.one_apply]
  by_cases h : i = j
  · simp [h, invM]
    field_simp
  · simp [h, Ne.symm h]

theorem kernel_cogram (p : ℕ) : kernel p * (kernel p)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp (kernel_gram _)

theorem frame_split (p : ℕ) : frame p = diagonal twist * kernel p := by
  ext z l
  rw [diagonal_mul]
  exact labeled_eq l z

theorem twist_gram (p : ℕ) :
    (diagonal (twist (p := p)))ᴴ * diagonal twist = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
  · simp [h]

theorem frame_gram (p : ℕ) : (frame p)ᴴ * frame p = 1 := by
  rw [frame_split, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _)ᴴ,
    twist_gram, Matrix.one_mul, kernel_gram]

theorem frame_cogram (p : ℕ) : frame p * (frame p)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp (frame_gram _)

def coeff (v : Ket (Pair p)) : Ket (Label p) := (frame p)ᴴ *ᵥ v

theorem expansion (v : Ket (Pair p)) : frame p *ᵥ coeff v = v := by
  rw [coeff, mulVec_mulVec, frame_cogram, one_mulVec]

theorem parseval (v : Ket (Pair p)) : len (coeff v) = len v :=
  isIso_gram (frame p)ᴴ (by rw [conjTranspose_conjTranspose, frame_cogram]) v

end LinearQFT.Resource
