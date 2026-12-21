import UnitaryQFT.Product.TransferAxis

/-! Appendix G.4. One cyclic word has a bounded exponential moment for
the number of new active positions. We use dyadic translations to
avoid counting annuli for the geometric kernel. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic
open scoped Real ComplexConjugate Classical
variable {M p D c : ℕ} [NeZero M]

/-- Phase contributed by one dyadic frequency after changing representatives. -/
def tone (M : ℕ) (u : Word (2*p)) (c : ℕ) (b t : ℤ) :=
  χ (u * ((c:Word (2*p)) * (t : Word (2*p)))) * turn (-((b:ℝ)*t) / (M*2^(2*p)))

def signal (M : ℕ) [NeZero M] (u : Word (2*p)) (c : ℕ) (b : ℤ) (x : ZMod M) :=
  tone M u c b x.val

omit [NeZero M] in
theorem tone_unit (u : Word (2*p)) (b t : ℤ) : ‖tone M u c b t‖ = 1 := by
  simp [tone]

omit [NeZero M] in
theorem tone_add (u : Word (2*p)) (b t s : ℤ) :
    tone M u c b (t+s) = tone M u c b t * tone M u c b s := by
  simp only [tone,Int.cast_add,mul_add,χ_add,neg_add,add_div,turn_add]
  ring

omit [NeZero M] in
theorem tone_sub (u : Word (2*p)) (b t s : ℤ) :
    tone M u c b (t-s) = tone M u c b t * conj (tone M u c b s) := by
  rw [← sub_add_cancel t s]
  simp only [add_sub_cancel_right,tone_add,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,tone_unit]
  norm_num

def dim (D : ℕ) := 1/(16*(D:ℝ))

theorem perturbation {b : ℤ} (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    (hb : |(b:ℝ)| ≤ M) {j : ℕ} (hj : j < p) :
    ‖turn (-((b:ℝ)*2^j)/(M*2^(2*p))) - 1‖ ≤ 1/(D:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hs : (2:ℝ)^j ≤ 2^p := pow_le_pow_right₀ (by norm_num) hj.le
  have hD' : 8*(D:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast (show 8*D ≤ 2^p by omega)
  refine (turn_small _).trans ?_
  rw [abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^j),
      abs_of_pos (by positivity : 0 < (M:ℝ)*2^(2*p)),two_mul p,pow_add]
  calc
    _ ≤ 8*(M*2^p/((M:ℝ)*(2^p*2^p))) := by gcongr; linarith [Real.pi_lt_four]
    _ ≤ _ := by field_simp; linarith

theorem tone_small {b : ℤ} (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    (hb : |(b:ℝ)| ≤ M) (hc : c=1 ∨ c=2^p+1)
    (u : Word (2*p)) {j : ℕ} (hj : j < p)
    (ha : Mask.near (2^j * u) < dim D)
    (ha' : Mask.near (2^(p+j) * u) < dim D) :
    ‖tone M u c b (2^j) - 1‖ ≤ 2/(D:ℝ) := by
  have he (x y : ℂ) (hx : ‖x‖ = 1) : ‖x*y-1‖ ≤ ‖y-1‖ + ‖x-1‖ := by
    rw [show x*y - 1 = x*(y-1)+(x-1) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_mul,hx,one_mul])
  have ht : 8 * dim D = 1/(2*(D:ℝ)) := by unfold dim; ring
  have hs (x : Word (2*p)) (hx : Mask.near x < dim D) :
      ‖χ x - 1‖ ≤ 1/(2*(D:ℝ)) :=
    (near_upper x).trans ((mul_le_mul_of_nonneg_left hx.le (by norm_num)).trans_eq ht)
  unfold tone
  push_cast
  refine (he _ _ (norm_χ _)).trans ?_
  have hi := perturbation hp hD hw hb hj
  have hi' : 1/(D:ℝ) = 2*(1/(2*D)) := by ring
  have hi'' : 2/(D:ℝ) = 4*(1/(2*D)) := by ring
  have hx : 0 ≤ 1/(2*(D:ℝ)) := by positivity
  rcases hc with rfl | rfl
  · rw [Nat.cast_one,one_mul,mul_comm u]
    linarith [hs _ ha]
  · rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,add_mul,one_mul,
      ← pow_add,mul_add,mul_comm u,mul_comm u,χ_add]
    linarith [he _ (χ (2^j*u)) (norm_χ (2^(p+j)*u)),hs _ ha,hs _ ha']

theorem tone_error (u : Word (2*p)) (b : ℤ) (j : ℕ) (hj : 2^j < M) :
    ∑ v, prob (signal M u c b) v *
      ‖ZMod.stdAddChar (2^j*v) - tone M u c b (2^j)‖^2 ≤ 4*(2:ℝ)^j/M := by
  have he : ((2^j):ZMod M).val = 2^j := by
    rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
  have h := translation_bound (signal M u c b) (fun _ => tone_unit ..)
    (2^j) (tone M u c b (2^j)) (tone_unit ..) (fun t ht => by
      rw [signal,signal,ZMod.val_add_of_lt ht,he,Nat.cast_add,Nat.cast_pow,
        Nat.cast_ofNat,tone_add,mul_comm])
  simpa only [he,Nat.cast_pow,Nat.cast_ofNat] using h

end UnitaryQFT.Product.Transfer
