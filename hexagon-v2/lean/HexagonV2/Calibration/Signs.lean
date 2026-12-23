import HexagonV2.Calibration.Tower

/-!
# Exact comparisons in a bounded trace

Both possible squared differences are tested. This gives a fixed arithmetic
bound valid at zero as well as arbitrarily close to zero.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

namespace Tower
open Trace

variable {b c d e n : ℕ}

def sign : {n : ℕ} → Rad n → Trace Bool
  | 0,x => issue (.nonneg (Rad.base x))
  | n+1,x =>
    let a := sign x.1
    let b := sign x.2
    let u := mul x.1 x.1
    let t := mul x.2 x.2
    let k := load (Rad.squareRootRadicand n)
    let v := mul t.out k.out
    let i := sub u.out v.out
    let j := sub v.out u.out
    let f := sign i.out
    let g := sign j.out
    let y := if a.out then (if b.out then true else f.out)
      else (if b.out then g.out else false)
    a.seq (b.seq (u.seq (t.seq (k.seq (v.seq (i.seq (j.seq (f.seq (g.seq (Trace.pure y))))))))))

@[simp] theorem sign_out (x : Rad n) : (sign x).out = x.nonneg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sign,Rad.nonneg]
    simp only [out_seq,Trace.pure,ih,sub_out,mul_out,load_out]

def signWidth (n b : ℕ) := 4^n * (b + growth n + 3)

theorem width_ge (n b : ℕ) : b + growth n + 3 ≤ signWidth n b :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem width_mono (n : ℕ) (h : b ≤ c) : signWidth n b ≤ signWidth n c :=
  Nat.mul_le_mul_left _ (by omega)

theorem width_step (n b : ℕ) :
    signWidth n (b+b+growth (n+1)) ≤ signWidth (n+1) b := by
  unfold signWidth
  rw [pow_succ,mul_assoc,growth]
  apply Nat.mul_le_mul_left
  omega

theorem sign_safe {x : Rad n} (hx : Fits x d b) :
    (sign x).Safe (signWidth n b) (12^n) := by
  induction n generalizing b d with
  | zero =>
    exact issue_safe (op:=.nonneg (Rad.base x))
      ⟨d,Binary.mono hx (by have := width_ge 0 b; omega)⟩
  | succ n ih =>
    let r := b+b+growth (n+1)
    let R := signWidth (n+1) b
    have hr : r + growth n + 3 ≤ R := (width_ge n r).trans (width_step n b)
    have h : b+b+growth n ≤ r-1 := by unfold r; rw [growth]; omega
    have h' : b+b+growth n+2+growth n ≤ r-1 := by unfold r; rw [growth]; omega
    have hc : signWidth n b ≤ R :=
      (width_mono n (by unfold r; omega : b ≤ r)).trans (width_step n b)
    have hu := (hx.1.mul hx.1).mono h
    have ht := hx.2.mul hx.2
    have hk := Fits.radicand n
    have hv := (ht.mul hk).mono h'
    have ha := (ih hx.1).mono hc le_rfl
    have hb := (ih hx.2).mono hc le_rfl
    have hd := (mul_safe hx.1 hx.1).mono (by omega : _ ≤ R) le_rfl
    have he := (mul_safe hx.2 hx.2).mono (by omega : _ ≤ R) le_rfl
    have hf := (load_safe hk).mono (by omega : _ ≤ R) le_rfl
    have hg := (mul_safe ht hk).mono (by omega : _ ≤ R) le_rfl
    have hi := (sub_safe hu hv).mono (by omega : _ ≤ R) le_rfl
    have hj := (sub_safe hv hu).mono (by omega : _ ≤ R) le_rfl
    have h₀ : r-1+1 ≤ r := by omega
    have hm := (ih ((hu.sub hv).mono h₀)).mono (width_step n b) le_rfl
    have hn := (ih ((hv.sub hu).mono h₀)).mono (width_step n b) le_rfl
    rw [sign]
    simp only [mul_out,sub_out,load_out]
    apply (ha.seq (hb.seq (hd.seq (he.seq (hf.seq (hg.seq (hi.seq (hj.seq
      (hm.seq (hn.seq (pure_safe _))))))))))).mono le_rfl
    rw [pow_succ]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 12) n
    have := Nat.pow_le_pow_left (by decide : 8 ≤ 12) n
    omega

end Tower

end HexagonV2.Calibration
