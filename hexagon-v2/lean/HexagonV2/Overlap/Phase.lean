import HexagonV2.Overlap.Expansion

/-!
# Restoring the missing phase

The residual is evaluated on the *original* input and the *combined*
output. The two phase factors below belong to the desired transform
and to the parallel short transforms, respectively.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

def residualAt (a : Source M g) (z : Middle M g) (i : Fin g) : ℝ :=
  (low z i.succ).val * (beta a.1 i - (a.2 i).val) / (M:ℝ)^2 +
    signed (high z i) * beta a.1 i / M

def residual (a b : Source M g) : ℝ :=
  ∑ i, residualAt a ((output M g).symm b) i

private theorem last (x : ZMod (M^(g+1))) (u : ZMod M) :
    turn ((x.val:ℝ)*u.val/M) = ZMod.stdAddChar (digit x 0 * u) := by
  have ha : ((x.val : ℤ) : ZMod M) = digit x 0 := by simp [digit]
  have hb : ((u.val : ℤ) : ZMod M) = u := by simp
  symm
  simpa only [ha,hb,Int.cast_natCast] using character (M:=M) (x.val:ℤ) (u.val:ℤ)

theorem short (a : Source M g) (z : Middle M g) (i : Fin g) :
    ZMod.stdAddChar ((encode a).1 i * z.1 i) =
      turn (((M:ℝ)*(digit a.1 i.succ).val + (a.2 i).val + (digit a.1 i.castSucc).val) *
      lifted z i / (M:ℝ)^2) := by
  let s : ℤ := M*(digit a.1 i.succ).val + (a.2 i).val + (digit a.1 i.castSucc).val
  have hs : (s : ZMod (M^2)) = (encode a).1 i := by simp [s,encode,pair]
  have hh := character (M:=M^2) s (lifted z i)
  rw [hs,lifted_cast] at hh
  rw [hh]
  unfold s; push_cast; rfl

theorem single (a : Source M g) (z : Middle M g) (i : Fin g) :
    turn ((a.1.val:ℝ)*lifted z i/(M:ℝ)^(i.val+2)) *
      ZMod.stdAddChar (a.2 i * high z i) =
    ZMod.stdAddChar ((encode a).1 i * z.1 i) * turn (residualAt a z i) := by
  have hd : (((a.2 i).val : ℤ) : ZMod M) = a.2 i := by simp
  have hh := character (M:=M) ((a.2 i).val:ℤ) (signed (high z i))
  rw [hd,signed_cast,Int.cast_natCast] at hh
  let j : ℤ := (a.1.val/M^(i.val+2) : ℕ) * lifted z i
  rw [hh,short,← turn_add,← turn_add]
  conv_rhs => rw [← one_mul (turn _),← periodic j,← turn_add]
  rw [mul_comm (a.1.val:ℝ),mul_div_assoc,separate]
  congr 1
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  unfold j residualAt lifted
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast]
  field_simp
  ring

def desiredPhase (a b : Source M g) : ℂ :=
  ZMod.stdAddChar (a.1*b.1) * ∏ i, ZMod.stdAddChar (a.2 i * b.2 i)

def shortPhase (s z : Middle M g) : ℂ :=
  ZMod.stdAddChar (s.2*z.2) * ∏ i, ZMod.stdAddChar (s.1 i*z.1 i)

/-- The phase identity in the overlapping-word construction, including
the sign extension of the high words and the offset transforms. -/
theorem phase_identity (a b : Source M g) :
    desiredPhase a b =
    shortPhase (input M g a) ((output M g).symm b) * turn (residual a b) := by
  obtain ⟨z,rfl⟩ := (output M g).surjective b
  rw [residual,Equiv.symm_apply_apply,turn_sum]
  change desiredPhase a (decode z) = shortPhase (encode a) z * _
  rw [desiredPhase,shortPhase,global,last,mul_assoc,← prod_mul_distrib]
  change ZMod.stdAddChar ((encode a).2*z.2) *
    (∏ i, turn ((a.1.val:ℝ)*lifted z i/(M:ℝ)^(i.val+2)) *
      ZMod.stdAddChar (a.2 i * high z i)) = _
  simp_rw [single]
  rw [prod_mul_distrib,mul_assoc]

end HexagonV2.Overlap
