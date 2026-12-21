import UnitaryQFT.Subword.Planes
import UnitaryQFT.Subword.Overlap

/-!
# From additive errors to binary errors

An encoder row is a sum of inputs represented by a binary expression.
Reusing a computed sum does not affect the identities here. The offset
at each node uses only the low bits entering that node.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Matrix Finset

variable {p k : ℕ} {I : Type}

/-- Reindex the Fourier states by the inverse of the subtraction gate. -/
theorem fourier_add (a b z y : Word p) :
    qft p (z+y) a * qft p y b = qft p z a * qft p y (a+b) := by
  simp only [qft_apply, mul_add, add_mul, χ_add]
  ring

def carry (a b : Word p) (j : Fin p) :=
  decide (2^j.val ≤ a.val % 2^j.val + b.val % 2^j.val)

private theorem parity (a b : ℕ) (c : Bool) :
    decide ((a+b+(if c then 1 else 0)) % 2 = 1) =
      (decide (a%2=1) ^^ decide (b%2=1) ^^ c) := by
  cases c <;> by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb] <;> omega

theorem addition_bit (a b : Word p) (j : Fin p) :
    bit (a+b) j = (bit a j ^^ bit b j ^^ carry a b j) := by
  simp only [bit, ZMod.val_add, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.add_div (by positivity)]
  simpa only [carry, decide_eq_true_eq] using parity (a.val/2^j.val) (b.val/2^j.val) (carry a b j)

inductive Row (k : ℕ)
  | zero
  | input (i : Fin k)
  | add (a b : Row k)

def Row.encode (t : Bits k) : Row k → Bool
  | .zero => false
  | .input i => t i
  | .add a b => a.encode t ^^ b.encode t

def Row.lift (t : Fin k → Word p) : Row k → Word p
  | .zero => 0
  | .input i => t i
  | .add a b => a.lift t + b.lift t

def Row.offset (t : Fin k → Word p) (j : Fin p) : Row k → Bool
  | .zero => false
  | .input _ => false
  | .add a b => a.offset t j ^^ b.offset t j ^^ carry (a.lift t) (b.lift t) j

def message (t : Fin k → Word p) (j : Fin p) : Bits k := fun i => bit (t i) j

theorem Row.plane (t : Fin k → Word p) (j : Fin p) (R : Row k) :
    bit (R.lift t) j = (R.encode (message t j) ^^ R.offset t j) := by
  induction R with
  | zero => simp [lift, encode, offset]
  | input i => simp [lift, encode, offset, message]
  | add a b ha hb =>
    rw [lift, encode, offset, addition_bit, ha, hb]
    generalize a.encode (message t j) = x
    generalize a.offset t j = y
    generalize b.encode (message t j) = z
    generalize b.offset t j = u
    generalize carry (a.lift t) (b.lift t) j = v
    cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> rfl

def encodeRows (R : I → Row k) (t : Bits k) := fun i => (R i).encode t

def adjusted (R : I → Row k) (t : Fin k → Word p) (e : I → Word p) (j : Fin p) (i : I) :=
  let v := (R i).lift t
  bit (v + e i) j ^^ carry v (e i) j ^^ (R i).offset t j ^^ previous (e i) j

/-- After removing the two carries and the previous error bit, the noise
is precisely the transition plane. -/
theorem transition_decode (R : I → Row k) (t : Fin k → Word p)
    (e : I → Word p) (j : Fin p) :
    adjusted R t e j = fun i => encodeRows R (message t j) i ^^ plane j e i := by
  funext i
  unfold adjusted encodeRows plane LinearQFT.transition
  dsimp only
  rw [addition_bit, Row.plane]
  generalize (R i).encode (message t j) = a
  generalize (R i).offset t j = b
  generalize bit (e i) j = c
  generalize carry ((R i).lift t) (e i) j = u
  generalize previous (e i) j = v
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl


/-- Evaluation modulo 2^j depends only on the already recovered planes. -/
theorem Row.low {t t' : Fin k → Word p} {j : Fin p}
    (ht : ∀ i, (t i).val % 2^j.val = (t' i).val % 2^j.val) (R : Row k) :
    (R.lift t).val % 2^j.val = (R.lift t').val % 2^j.val := by
  induction R with
  | zero => rfl
  | input i => exact ht i
  | add a b ha hb =>
    have hd : 2^j.val ∣ 2^p := pow_dvd_pow _ j.isLt.le
    rw [lift, lift, ZMod.val_add, ZMod.val_add, Nat.mod_mod_of_dvd _ hd,
      Nat.mod_mod_of_dvd _ hd, Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem Row.offset_low {t t' : Fin k → Word p} {j : Fin p}
    (ht : ∀ i, (t i).val % 2^j.val = (t' i).val % 2^j.val) (R : Row k) :
    R.offset t j = R.offset t' j := by
  induction R with
  | zero => rfl
  | input _ => rfl
  | add a b ha hb =>
    rw [offset, offset, ha, hb]
    unfold carry
    rw [a.low ht, b.low ht]

theorem adjusted_low {t t' : Fin k → Word p} {e e' : I → Word p} {j : Fin p}
    (R : I → Row k) (ht : ∀ i, (t i).val % 2^j.val = (t' i).val % 2^j.val)
    (he : ∀ i, (e i).val % 2^j.val = (e' i).val % 2^j.val) :
    adjusted R t e j = fun i =>
      bit ((R i).lift t + e i) j ^^ carry ((R i).lift t') (e' i) j ^^
        (R i).offset t' j ^^ previous (e' i) j := by
  funext i
  have hp : previous (e i) j = previous (e' i) j := by
    have H := he i
    cases j with
    | mk l _ =>
      cases l with
      | zero => rfl
      | succ l =>
        have hb := congrArg (fun x : ℕ => x.testBit l) H
        simpa [previous, bit, Nat.testBit_mod_two_pow] using hb
  simp only [adjusted, carry, Row.low ht, he, Row.offset_low ht, hp]

variable [Fintype I] [DecidableEq I]

/-- At most 28 diagonals are needed for the transition threshold alone.
The separate masking argument may require a larger constant. -/
theorem transition_threshold (hw : 28 ≤ w) :
    16 * Real.pi^2 / 4^w ≤ 1 / 2^48 := by
  calc
    _ ≤ 16 * (4:ℝ)^2 / 4^28 := by
      exact div_le_div₀ (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2)
          (by norm_num)) (by norm_num) (pow_le_pow_right₀ (by norm_num) hw)
    _ = _ := by norm_num

theorem recovery_failure (hw : 0 < w) (t : Fin k → Word p)
    (small : 16 * Real.pi^2 / 4^w ≤ 1 / 2^48)
    (R : I → Row k) (decode : (I → Bool) → Bits k)
    (code : ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure (encodeRows R) decode) ≤ 1 / (k:ℝ)^5) :
    (independent (fun i => estimateLaw hw ((R i).lift t))).prob
      (fun e => ∃ j, decode (adjusted R t e j) ≠ message t j) ≤ (p:ℝ) / (k:ℝ)^5 := by
  refine le_trans (Law.prob_mono _ ?_) (any_plane_failure hw
    (fun i => (R i).lift t) small (encodeRows R) decode code)
  rintro e ⟨j,h⟩
  rw [transition_decode] at h
  exact ⟨j, message t j,h⟩

end UnitaryQFT.Subword
