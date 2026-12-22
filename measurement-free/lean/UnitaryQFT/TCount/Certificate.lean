import UnitaryQFT.TCount.Contraction

/-! A four-qubit stabilizer input and a separating projector. The
finite sums are checked by kernel reduction on integers. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

namespace Four

/-- Kernel-computable versions of the sums over bits and over words. -/
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, f i) = total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,total,ih]

theorem ws (f : ℕ → ℤ) :
    ∑ y : Word 4, f y.val = total f 16 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv (2^4)).toEquiv]
  change ∑ y : Fin (2^4), f y.val = _
  rw [Fin.sum_univ_eq_sum_range,total_sum]; rfl

abbrev Table := ℕ → ℤ × ℤ
def sign (x : ℕ) : ℤ :=
  if ((x.testBit 2 && x.testBit 1) ^^ (x.testBit 3 && x.testBit 0) ^^
      (x.testBit 3 && x.testBit 1)) then -1 else 1

def uRaw : Table := fun x => (sign x,0)
def wRaw : Table
  | 0 => (4,0)
  | 1 => (5,3)
  | 2 => (-3,3)
  | 3 => (0,2)
  | 4 => (4,0)
  | 5 => (-6,2)
  | 6 => (3,3)
  | 7 => (1,3)
  | 8 => (4,0)
  | 9 => (1,-3)
  | 10 => (3,-3)
  | 11 => (-6,-2)
  | 12 => (4,0)
  | 13 => (0,-2)
  | 14 => (-3,-3)
  | _ => (5,-3)

def cpx (z : ℤ × ℤ) : ℂ := z.1 + z.2 * Complex.I
def vector (a : Table) : Ket (Word 4) := fun x => cpx (a x.val)
def u : Ket (Word 4) := (4:ℂ)⁻¹ • vector uRaw
def w : Ket (Word 4) := vector wRaw

def mask : Word 4 × Word 4 ≃ (Fin 4 → Axis) :=
  ((bitsEquiv 4).prodCongr (bitsEquiv 4)).trans
    (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Bool) (fun _ => Bool)).symm

def shift (p y : Word 4) : Word 4 := ↑(p.val ^^^ y.val)

@[simp] theorem shift_val (p y : Word 4) : (shift p y).val = (p.val ^^^ y.val) := by
  rw [shift,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (ZMod.val_lt p) (ZMod.val_lt y))]

def exponent (a b y : Bool) : ℕ := (a && b).toNat + 2*(b && y).toNat
def eBit (p q y i : ℕ) := exponent (p.testBit i) (q.testBit i) (y.testBit i)
def power (p q y : ℕ) := eBit p q y 0 + eBit p q y 1 + eBit p q y 2 + eBit p q y 3

theorem entry (p q x y : Word 4) :
    (words 4).op (mask (p,q)) x y =
      if x = shift p y then Complex.I ^ power p.val q.val y.val else 0 := by
  have he (a b c d : Bool) : sigma (a,b) c d =
      if c = (a ^^ d) then Complex.I ^ exponent a b d else 0 := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [sigma,exponent,pow_succ,Complex.I_mul_I]
  change (∏ i : Fin 4, sigma (bit p i,bit q i) (bit x i) (bit y i)) = _
  have hx : (∀ i : Fin 4, bit x i = (bit p i ^^ bit y i)) ↔ x = shift p y := by
    rw [← (bitsEquiv 4).injective.eq_iff (a:=x) (b:=shift p y), funext_iff]
    simp only [bitsEquiv_apply,bit,shift_val,Nat.testBit_xor]
  simp only [he,Fintype.prod_ite_zero,hx,prod_pow_eq_pow_sum]
  congr 2
  simp [Fin.sum_univ_succ,power,eBit,bit,add_assoc]

def part (e : ℕ) (x y : ℤ × ℤ) : ℤ :=
  let a := x.1*y.1 + x.2*y.2
  let b := x.2*y.1 - x.1*y.2
  if e%4 = 0 then a else if e%4 = 1 then b else if e%4 = 2 then -a else -b

theorem part_real (e : ℕ) (x y : ℤ × ℤ) :
    (conj (cpx x) * Complex.I^e * cpx y).re = (part e x y : ℝ) := by
  have he : Complex.I^e = Complex.I^(e%4) := by
    conv_lhs => rw [← Nat.mod_add_div e 4,pow_add,pow_mul,Complex.I_pow_four,one_pow,mul_one]
  rw [he]
  have h := Nat.mod_lt e (by decide : 0<4)
  unfold part
  generalize e % 4 = z at *
  interval_cases z
  all_goals norm_num [cpx,Complex.mul_re,Complex.mul_im,pow_succ,Complex.I_mul_I]
  all_goals ring

def coeff (a : Table) (p q : ℕ) :=
  total (fun y => part (power p q y) (a (p ^^^ y)) (a y)) 16

theorem value (a : Table) (p q : Word 4) :
    (words 4).r (vector a) (mask (p,q)) = (coeff a p.val q.val : ℝ) := by
  rw [Frame.r,ev_sum,sum_comm]
  unfold coeff
  rw [← ws,Int.cast_sum,Complex.re_sum]
  apply sum_congr rfl; intro y _
  rw [sum_eq_single (shift p y)]
  · rw [entry,if_pos rfl,vector,vector,part_real,shift_val]
  · intro x _ h; rw [entry,if_neg h,mul_zero,zero_mul]
  · simp

def excess (p q : ℕ) := max (0:ℤ) (|coeff wRaw p q|-120)

/- Finite enumerations in the stabilizer test. -/
set_option maxHeartbeats 800000 in
theorem excess_check : total (fun p => total (excess p) 16) 16 = 464 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem input_check : ∀ p q : Fin 16,
    coeff uRaw p.val q.val = 0 ∨ coeff uRaw p.val q.val = 16 ∨ coeff uRaw p.val q.val = -16 := by
  decide +kernel

theorem lengths : coeff uRaw 0 0 = 16 ∧ coeff wRaw 0 0 = 312 := by decide +kernel

theorem norm_table (a : Table) :
    len (vector a)^2 = (coeff a 0 0 : ℝ) := by
  have he : mask (0,0) = (words 4).ident := by
    funext j
    change (bit (0:Word 4) j,bit (0:Word 4) j) = idA
    simp [idA]
  simpa only [he,Frame.identity,ZMod.val_zero] using value a 0 0

theorem norm_u : len u = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [u,len_smul,mul_pow,norm_table,lengths.1]
  norm_num

theorem norm_w : len w ^2 = 312 := by
  rw [w,norm_table,lengths.2]; norm_num

theorem stable_u : (words 4).Stable u := by
  intro j
  obtain ⟨⟨p,q⟩,rfl⟩ := mask.surjective j
  have h := input_check ⟨p.val,ZMod.val_lt p⟩ ⟨q.val,ZMod.val_lt q⟩
  dsimp only at h
  rw [norm_u,u,Frame.scale_r,value]
  rcases h with h|h|h <;> rw [h] <;> norm_num

theorem excess_w : ∑ j, max 0 (|(words 4).r w j|-120) = (464:ℝ) := by
  have h : ∑ p : Word 4, ∑ q : Word 4, excess p.val q.val = 464 := by
    have H (p : Word 4) : ∑ q : Word 4, excess p.val q.val = total (excess p.val) 16 :=
      ws (excess p.val)
    simp_rw [H]
    exact (ws (fun a => total (excess a) 16)).trans excess_check
  rw [← Equiv.sum_comp mask,Fintype.sum_prod_type]
  simp only [w,value]
  unfold excess at h
  exact_mod_cast h
end Four
