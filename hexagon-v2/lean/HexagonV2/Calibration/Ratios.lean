import HexagonV2.Calibration.Signs

/-!
# Arithmetic cost of exact dyadic search

There is one traced sign computation per midpoint. All midpoints have
at most p+1 bits, as also certified by the search transcript.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

namespace Tower
open Trace

variable {b c d e n p m l : ℕ} {x y : Rad n}

def test (x y : Rad n) (k : ℕ) :=
  let v := load (Rad.rat (n:=n) k)
  let t := mul v.out y
  let a := sub x t.out
  v.seq (t.seq (a.seq (sign a.out)))

@[simp] theorem test_out (x y : Rad n) (k : ℕ) : (test x y k).out = ratioTest x y k := by
  simp only [test,out_seq,sign_out,sub_out,mul_out,load_out,ratioTest]

def testWidth (n p b c : ℕ) := signWidth n (b+c+p+growth n+2)

theorem integer {k : ℕ} (h : k ≤ 2^p) :
    Fits (Rad.rat (n:=n) k) 0 p :=
  Fits.rat ⟨by omega,(k:ℤ),by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h,by simp⟩

theorem test_safe (hx : Fits x d b) (hy : Fits y e c) (k : ℕ) (hk : k < 2^(p+1)) :
    (test x y k).Safe (testWidth n p b c) (5*12^n) := by
  let r := b+c+p+growth n+2
  have hr : r + growth n + 3 ≤ testWidth n p b c := width_ge _ _
  have hv := integer (n:=n) hk.le
  have ht := hv.mul hy
  have ha := ((hx.plus ht.den).sub (ht.plus_left hx.den)).mono (by unfold r; omega : _ ≤ r)
  have hi := (load_safe hv).mono (by unfold r at hr; omega : _ ≤ testWidth n p b c) le_rfl
  have hj := (mul_safe hv hy).mono (by unfold r at hr; omega : _ ≤ testWidth n p b c) le_rfl
  have hl := (sub_safe (hx.plus ht.den) (ht.plus_left hx.den)).mono
    (by unfold r at hr; omega : _ ≤ testWidth n p b c) le_rfl
  rw [test]
  simp only [load_out,mul_out,sub_out]
  apply (hi.seq (hj.seq (hl.seq (sign_safe ha)))).mono le_rfl
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 12) n
  have := Nat.pow_le_pow_left (by decide : 8 ≤ 12) n
  omega

def bisect (x y : Rad n) : ℕ → ℕ → Trace Search
  | 0,l => Trace.pure ⟨l,[]⟩
  | m+1,l =>
    let k := l+2^m
    let a := test x y k
    let r := bisect x y m (if a.out then k else l)
    a.seq (r.map (fun h => ⟨h.answer,k::h.queries⟩))

@[simp] theorem bisect_out (x y : Rad n) (m l : ℕ) :
    (bisect x y m l).out = search (ratioTest x y) m l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => simp only [bisect,search,out_seq,out_map,test_out,ih]

theorem bisect_safe (hx : Fits x d b) (hy : Fits y e c) (hl : l+2^m ≤ 2^(p+1)) :
    (bisect x y m l).Safe (testWidth n p b c) (m*(5*12^n)) := by
  induction m generalizing l with
  | zero => rw [bisect,zero_mul]; exact pure_safe _
  | succ m ih =>
    rw [pow_succ] at hl
    have := Nat.two_pow_pos m
    rw [bisect,add_mul,one_mul,add_comm (m*_)]
    apply Trace.Safe.seq (test_safe hx hy _ (by omega))
    apply Trace.Safe.map
    exact ih (by split <;> omega)

def ratioRun (p : ℕ) (x y : Rad n) := bisect x y (p+1) 0

@[simp] theorem ratioRun_out (p : ℕ) (x y : Rad n) :
    (ratioRun p x y).out = ratio p x y :=
  bisect_out _ _ _ _

theorem ratioRun_safe (hx : Fits x d b) (hy : Fits y e c) (p : ℕ) :
    (ratioRun p x y).Safe (testWidth n p b c) ((p+1)*(5*12^n)) :=
  bisect_safe hx hy (by simp)

end Tower

end HexagonV2.Calibration
