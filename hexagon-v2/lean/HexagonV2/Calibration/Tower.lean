import HexagonV2.Calibration.Trace

/-!
# Tracing the arithmetic of nested quadratic extensions

The tower product descends to five smaller products, one involving
the fixed radicand. The denominator of that radicand is one.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

namespace Tower
open Trace

variable {b c d e n : ℕ}

def load : {n : ℕ} → Rad n → Trace (Rad n)
  | 0,x => issue (.read (Rad.base x))
  | _+1,x => (load x.1).pair (load x.2)

def neg : {n : ℕ} → Rad n → Trace (Rad n)
  | 0,x => issue (.neg (Rad.base x))
  | _+1,x => (neg x.1).pair (neg x.2)

def add : {n : ℕ} → Rad n → Rad n → Trace (Rad n)
  | 0,x,y => issue (.add (Rad.base x) (Rad.base y))
  | _+1,x,y => (add x.1 y.1).pair (add x.2 y.2)

def sub (x y : Rad n) : Trace (Rad n) :=
  let v := neg y
  v.seq (add x v.out)

def mul : {n : ℕ} → Rad n → Rad n → Trace (Rad n)
  | 0,x,y => issue (.mul (Rad.base x) (Rad.base y))
  | n+1,x,y =>
    let a := mul x.1 y.1
    let b := mul x.2 y.2
    let k := load (Rad.squareRootRadicand n)
    let v := mul b.out k.out
    let u := mul x.1 y.2
    let w := mul x.2 y.1
    let h := add a.out v.out
    let l := add u.out w.out
    a.seq (b.seq (k.seq (v.seq (u.seq (w.seq (h.pair l))))))

@[simp] theorem load_out (x : Rad n) : (load x).out = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [load,out_pair,ih]; rfl

@[simp] theorem neg_out (x : Rad n) : (neg x).out = -x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [neg,out_pair,ih]; rfl

@[simp] theorem add_out (x y : Rad n) : (add x y).out = x+y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [add,out_pair,ih]; rfl

@[simp] theorem sub_out (x y : Rad n) : (sub x y).out = x-y := by
  rw [sub,out_seq,add_out,neg_out]; rfl

@[simp] theorem mul_out (x y : Rad n) : (mul x y).out = x*y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mul,out_seq,out_pair,add_out,ih,load_out]; rfl

variable {x y : Rad n}

theorem load_safe (hx : Fits x d b) : (load x).Safe b (2^n) := by
  induction n with
  | zero => exact issue_safe (op:=.read (Rad.base x)) ⟨d,hx⟩
  | succ n ih =>
    rw [load,pow_succ,mul_two]
    exact (ih hx.1).pair (ih hx.2)

theorem neg_safe (hx : Fits x d b) : (neg x).Safe b (2^n) := by
  induction n with
  | zero => exact issue_safe (op:=.neg (Rad.base x)) ⟨d,hx⟩
  | succ n ih =>
    rw [neg,pow_succ,mul_two]
    exact (ih hx.1).pair (ih hx.2)

theorem add_safe (hx : Fits x d b) (hy : Fits y e b) : (add x y).Safe b (2^n) := by
  induction n with
  | zero => exact issue_safe (op:=.add (Rad.base x) (Rad.base y)) ⟨⟨d,hx⟩,⟨e,hy⟩⟩
  | succ n ih =>
    rw [add,pow_succ,mul_two]
    exact (ih hx.1 hy.1).pair (ih hx.2 hy.2)

theorem sub_safe (hx : Fits x d b) (hy : Fits y e b) : (sub x y).Safe b (2*2^n) := by
  rw [sub,neg_out,two_mul]
  exact (neg_safe hy).seq (add_safe hx hy.neg)

theorem mul_safe (hx : Fits x d b) (hy : Fits y e c) :
    (mul x y).Safe (b+c+growth n) (8^n) := by
  induction n generalizing b c d e with
  | zero =>
    exact issue_safe (op:=.mul (Rad.base x) (Rad.base y))
      ⟨⟨d,Binary.mono hx (by omega)⟩,⟨e,Binary.mono hy (by omega)⟩⟩
  | succ n ih =>
    let r := b+c+growth (n+1)
    have h : b+c+growth n ≤ r := by unfold r; rw [growth]; omega
    have h' : b+c+growth n+2+growth n ≤ r := by unfold r; rw [growth]; omega
    have ha := hx.1.mul hy.1
    have hb := hx.2.mul hy.2
    have hu := hx.1.mul hy.2
    have hw := hx.2.mul hy.1
    have hk := Fits.radicand n
    have he := (ih hx.1 hy.1).mono h le_rfl
    have hf := (ih hx.2 hy.2).mono h le_rfl
    have hg := (load_safe hk).mono (by omega : 2 ≤ r) le_rfl
    have hh := (ih hb hk).mono h' le_rfl
    have hi := (ih hx.1 hy.2).mono h le_rfl
    have hj := (ih hx.2 hy.1).mono h le_rfl
    have ht := add_safe (ha.mono h) ((hb.mul hk).mono h')
    have hl := add_safe (hu.mono h) (hw.mono h)
    rw [mul]
    simp only [mul_out,load_out]
    apply (he.seq (hf.seq (hg.seq (hh.seq (hi.seq (hj.seq (ht.pair hl))))))).mono le_rfl
    rw [pow_succ]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 8) n
    omega

end Tower

end HexagonV2.Calibration
