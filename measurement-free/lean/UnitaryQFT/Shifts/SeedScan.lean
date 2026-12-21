import UnitaryQFT.Shifts.SeedRows

/-!
The bit scan receives only estimated labels. At each step we reconstruct
the low error bits by subtracting the encoding of the partially recovered
message. The decoder is then applied to one transition plane.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset

variable {k p : ℕ} {I : Type}

def received (R : I → Row k) (t : Fin k → Word p) (e : I → Word p) : I → Word p :=
  fun i => (R i).lift t + e i

def errors (R : I → Row k) (y : I → Word p) (u : Fin k → Word p) : I → Word p :=
  fun i => y i - (R i).lift u

def update (u : Fin k → Word p) (j : Fin p) (b : Bits k) : Fin k → Word p :=
  fun i => (bitsEquiv p).symm (fun l => if l = j then b i else bit (u i) l)

/-- Exactly one call to D for each of the first n bit positions, up to p. -/
def scan (R : I → Row k) (D : (I → Bool) → Bits k) (y : I → Word p) :
    ℕ → Fin k → Word p
  | 0 => fun _ => 0
  | n+1 =>
    let u := scan R D y n
    if h : n < p then
      let j : Fin p := ⟨n,h⟩
      update u j (D (adjusted R u (errors R y u) j))
    else u

theorem update_bit (u : Fin k → Word p) (j : Fin p) (b : Bits k) (i : Fin k) (l : Fin p) :
    bit (update u j b i) l = if l = j then b i else bit (u i) l := by
  rw [← bitsEquiv_apply, update, Equiv.apply_symm_apply]

private theorem mod_low {u t : Fin k → Word p} {j : Fin p}
    (hu : ∀ i, ∀ l : Fin p, l.val < j.val → bit (u i) l = bit (t i) l) (i : Fin k) :
    (u i).val % 2^j.val = (t i).val % 2^j.val := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases h : l < j.val
  · simpa only [bit, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and] using
      hu i ⟨l,h.trans j.isLt⟩ h
  · simp [Nat.testBit_mod_two_pow, h]

/-- Every carry and previous error bit used by the next step is correct
if the lower bits of the message are correct. -/
theorem next_column (R : I → Row k) (t : Fin k → Word p) (e : I → Word p)
    (u : Fin k → Word p) (j : Fin p)
    (hu : ∀ i, ∀ l : Fin p, l.val < j.val → bit (u i) l = bit (t i) l) :
    adjusted R u (errors R (received R t e) u) j = adjusted R t e j := by
  let e' := errors R (received R t e) u
  have heq (i : I) : (R i).lift u + e' i = (R i).lift t + e i := by
    simp [e',errors,received]
  have hw (i : I) : (e' i).val % 2^j.val = (e i).val % 2^j.val := by
    have hd : 2^j.val ∣ 2^p := pow_dvd_pow _ j.isLt.le
    have h := congrArg (fun x : Word p => x.val % 2^j.val) (heq i)
    simp only [ZMod.val_add, Nat.mod_mod_of_dvd _ hd] at h
    exact Nat.ModEq.add_left_cancel ((R i).low (mod_low hu)) h
  change adjusted R u e' j = _
  rw [adjusted_low R (mod_low hu) hw]
  simp only [heq]
  rfl

theorem scan_correct (R : I → Row k) (D : (I → Bool) → Bits k)
    (t : Fin k → Word p) (e : I → Word p)
    (good : ∀ j, D (adjusted R t e j) = message t j) :
    scan R D (received R t e) p = t := by
  have invariant (n : ℕ) (hn : n ≤ p) :
      ∀ i, ∀ l : Fin p, l.val < n →
        bit (scan R D (received R t e) n i) l = bit (t i) l := by
    induction n with
    | zero => intro i l hl; omega
    | succ n ih =>
      have h : n < p := hn
      intro i l hl
      rw [scan, dif_pos h]
      rw [next_column R t e _ _ (ih h.le), good, update_bit]
      split
      next he => subst l; rfl
      next he => exact ih h.le i l (by have := mt Fin.ext he; simp at this; omega)
  funext i
  exact (bitsEquiv p).injective (funext fun j => invariant p le_rfl i j j.isLt)

variable [Fintype I] [DecidableEq I]

theorem scan_failure {w : ℕ} (hw : 28 ≤ w) (t : Fin k → Word p)
    (R : I → Row k) (D : (I → Bool) → Bits k)
    (hc : ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure (encodeRows R) D) ≤ 1/(k:ℝ)^5) :
    (independent (fun i => estimateLaw (show 0 < w by omega) ((R i).lift t))).prob
      (fun e => scan R D (received R t e) p ≠ t) ≤ (p:ℝ) / (k:ℝ)^5 := by
  refine le_trans (Law.prob_mono _ ?_) (recovery_failure (by omega) t
    (transition_threshold hw) R D hc)
  intro e h
  by_contra! h'
  exact h (scan_correct R D t e h')

end UnitaryQFT.Seed
