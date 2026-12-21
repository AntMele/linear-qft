import UnitaryQFT.Quantum.Ideal
import UnitaryQFT.Circuit.Padding

/-! Extending an ideal dyadic channel to an arbitrary input length.
We append zero low bits to the input and discard the high bits of the
output. In the exact calculation these high bits are in the plus state. -/

noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Blocks Matrix

variable {s t : ℕ}

def embed (s t : ℕ) := perm (joinEquiv s t) * init (Word s) (0 : Word t)
def unpack (s t : ℕ) := perm (packOut s t).symm

theorem padded_identity (s t : ℕ) :
    unpack s t * (qft (s+t) * embed s t) = appendKet (Word s) (plus t) * qft s := by
  have he : unpack s t * (qft (s+t) * perm (joinEquiv s t)) =
      (qft (s+t)).submatrix (packOut s t) (joinEquiv s t) := by
    ext x y
    rw [unpack,perm_mul]
    simp [Matrix.mul_apply,perm]
  rw [embed, ← Matrix.mul_assoc (qft _), ← Matrix.mul_assoc, he]
  ext ⟨j,k⟩ i
  rw [mul_init, submatrix_apply, padding]
  simp [appendKet, plus, Matrix.mul_apply, ite_mul]

def truncate (s t : ℕ) (F : Process (Word (s+t)) (Word (s+t))) :=
  (((Process.single (embed s t)).seq F).seq (Process.single (unpack s t))).seq
    (readRight (Word s) (Word t))

theorem truncate_exact (X : Sq (Word s)) :
    (truncate s t (fourierChannel (s+t))).act X = (fourierChannel s).act X := by
  simp only [truncate, fourierChannel, Process.seq_act, Process.single_act]
  have h (U : Op (Word s) (Word (s+t))) (V : Sq (Word (s+t))) :
      V * (U * X * Uᴴ) * Vᴴ = V * U * X * (V * U)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h, show ∀ U : Op (Word s) (Word (s+t)),
      unpack s t * (U * X * Uᴴ) * (unpack s t)ᴴ =
      unpack s t * U * X * (unpack s t * U)ᴴ from fun U => by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc], padded_identity,
      conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (appendKet _ _),
      Matrix.mul_assoc (appendKet _ _), append_act, discard_right _ (len_plus t)]

theorem truncate_bound {F : Process (Word (s+t)) (Word (s+t))} {d : ℝ} (hf : F.TP)
    (he : Process.diamond F (fourierChannel (s+t)) ≤ d) :
    (truncate s t F).TP ∧ Process.diamond (truncate s t F) (fourierChannel s) ≤ d := by
  have hj : (Process.single (embed s t)).TP :=
    Process.TP.single ((perm_iso _).mul (init_iso _))
  have hk : (Process.single (unpack s t)).TP := Process.TP.single (perm_iso _)
  have hc : (truncate s t F).TP := ((hj.seq hf).seq hk).seq readRight_tp
  refine ⟨hc, (Process.diamond_le hc (fourier_tp s) _).mpr ?_⟩
  have h := (Process.diamond_le hf (fourier_tp _) _).mp he
  have h₁ := (Process.DiamondLE.refl _).seq h hj (fourier_tp _)
  have h₂ := h₁.seq (Process.DiamondLE.refl _) (hj.seq hf) hk
  have h₃ := h₂.seq (Process.DiamondLE.refl (readRight (Word s) (Word t)))
    ((hj.seq hf).seq hk) readRight_tp
  rw [zero_add,add_zero,add_zero] at h₃
  exact h₃.change (fun _ => rfl) (truncate_exact (t := t))

end UnitaryQFT.Dyadic
