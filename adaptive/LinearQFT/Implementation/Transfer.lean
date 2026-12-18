import LinearQFT.Implementation.Injection

/-!
Figure 2(b). The output register starts in |+⟩ on every wire. The input is
measured using the single-qubit procedure and a shift by minus the recorded
outcome returns the desired Fourier state on the output register.
-/

noncomputable section
namespace LinearQFT.Inject
open Resource Matrix Finset
open scoped ComplexConjugate

variable {a p : ℕ}

def meterRows (a : ℕ) : Sq (Word a) := of Meter.adaptiveBra
theorem rows_eq (a : ℕ) : meterRows a = (qft a)ᴴ := by
  ext i j
  exact Meter.adaptive_eq i j

def shiftBack (t : Word a) : Word a ≃ Word a := Equiv.addRight (-t)

def transfer (a : ℕ) : Process (Pair a) (Word a) :=
  ⟨Word a, fun t => perm (shiftBack t) * ((readLeft (Word a) (Word a)).K t *
    onLeft (meterRows a) (Word a))⟩

theorem transfer_entry (t z x y : Word a) :
    (transfer a).K t z (x,y) =
      if z+t = y then sc a * χ (-(t*x)) else 0 := by
  change (perm (shiftBack t) * ((readLeft (Word a) (Word a)).K t *
    onLeft (meterRows a) (Word a))) z (x,y) = _
  rw [perm_mul, readLeft_mul, onLeft_apply, rows_eq, conjTranspose_apply, qft_apply,
    Complex.star_def, map_mul, conj_sc, χ_neg]
  simp [shiftBack]

theorem transfer_tp (a : ℕ) : (transfer a).TP := by
  intro x
  let V := onLeft (meterRows a) (Word a)
  have he : IsIso V := by
    unfold V
    rw [rows_eq]
    exact (iqft_iso a).onLeft _
  change (∑ t : Word a, len ((perm (shiftBack t) * ((readLeft (Word a) (Word a)).K t *
    V)) *ᵥ x)^2) = _
  have hs (t : Word a) (y : Ket (Word a)) : len (perm (shiftBack t) *ᵥ y) = len y :=
    perm_iso _ _
  simp only [← mulVec_mulVec, hs]
  exact (readLeft_tp (A := Word a) (B := Word a) (V *ᵥ x)).trans (congrArg (· ^ 2) (he x))

def firstAddend (p a : ℕ) (z : Pair a) := scaled p a z.1.val
def secondAddend (p a : ℕ) (z : Pair a) : Word p := ↑z.2.val

def block (a : ℕ) (v : Ket (Pair p)) : Process (Word a) (Word a) :=
  ⟨Pair p × Word a, fun ⟨o,t⟩ => (transfer a).K t *
    ((coupling (firstAddend p a) (secondAddend p a) v).K o *
      appendKet (Word a) (plus a))⟩

theorem block_tp (a : ℕ) {v : Ket (Pair p)} (h : len v = 1) : (block a v).TP := by
  intro x
  let C := coupling (firstAddend p a) (secondAddend p a) v
  let U := appendKet (Word a) (plus a)
  change (∑ z : Pair p × Word a, len (((transfer a).K z.2 * (C.K z.1 * U)) *ᵥ x)^2) = _
  rw [Fintype.sum_prod_type]
  have hr (y : Ket (Pair a)) : (∑ t : Word a, len ((transfer a).K t *ᵥ y)^2) =
      len y^2 := transfer_tp a y
  simp only [← mulVec_mulVec, hr]
  exact (coupling_tp _ _ h (U *ᵥ x)).trans (congrArg (· ^ 2)
    (append_iso (A := Word a) (len_plus a) x))

theorem block_phase (h : a ≤ p) (x y : Word a) :
    χ (firstAddend p a (x,y) * secondAddend p a (x,y)) = χ (x*y) := by
  rw [firstAddend, secondAddend, χ_scaled_mul h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem transfer_fourier (t : Word a) :
    (transfer a).K t *
      (diagonal (fun z : Pair a => χ (z.1*z.2)) * appendKet (Word a) (plus a)) =
      sc a • qft a := by
  ext z x
  rw [Matrix.mul_apply, sum_eq_single (x,z+t), smul_apply, smul_eq_mul, qft_apply]
  · simp only [transfer_entry, diagonal_mul, appendKet, of_apply, plus, ite_true]
    have hh : χ (-(t*x)) * χ (x*(z+t)) = χ (x*z) := by
      rw [← χ_add]; congr 1; ring
    rw [← hh]
    ring
  · rintro ⟨i,j⟩ _ h
    by_cases hi : i = x
    · subst i
      have hj : z+t ≠ j := by intro e; exact h (by rw [e])
      simp [transfer_entry, hj]
    · simp [diagonal_mul, appendKet, hi]
  · simp

theorem block_branch (h : a ≤ p) (o : Pair p) (t : Word a) :
    (block a (choi p)).K (o,t) = (choi p o * sc a) • qft a := by
  change (transfer a).K t * ((coupling (firstAddend p a) (secondAddend p a) (choi p)).K o *
    appendKet (Word a) (plus a)) = _
  have hphase : (fun z => χ (firstAddend p a z * secondAddend p a z)) =
      (fun z : Pair a => χ (z.1*z.2)) := funext fun ⟨x,y⟩ => block_phase h x y
  rw [coupling_branch, hphase, Matrix.smul_mul, Matrix.mul_smul, transfer_fourier, smul_smul]

theorem block_exact (h : a ≤ p) : (block a (choi p)).Exact (qft a) := by
  refine ⟨fun z => choi p z.1 * sc a, fun ⟨o,t⟩ => block_branch h o t, ?_⟩
  change ∑ z : Pair p × Word a, ‖choi p z.1 * sc a‖^2 = 1
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow, norm_sc_sq, ← Finset.mul_sum]
  simp [choi, norm_labeled]
  field_simp

theorem block_probability (h : a ≤ p) (o : Pair p) (t : Word a) (x : Ket (Word a)) :
    len ((block a (choi p)).K (o,t) *ᵥ x)^2 =
      (((2:ℝ)^p)⁻¹)^2 * ((2:ℝ)^a)⁻¹ * len x^2 := by
  rw [block_branch h, smul_mulVec, len_smul, norm_mul, mul_pow, mul_pow, norm_sc_sq,
    choi, norm_labeled, qft_iso]

end LinearQFT.Inject
