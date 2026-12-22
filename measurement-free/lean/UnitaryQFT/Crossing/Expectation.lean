import UnitaryQFT.Crossing.Point

/-! Averaging the two kernels at a shared displacement yields the comparison loss times a known power of two. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


def gain (p q : ℕ) := debit p q - (p+1)

noncomputable section

def bin (b : Word q) (neg : Bool) (i : ℕ) :=
  ∑ j ∈ range (2^i), if allowed q neg (2^i+j) then
    (contribution b (residue q neg (2^i+j)):ℂ) else 0

variable (even : q/2+q/2=q) (hp : 0 < p) (hl : 5*p+4 ≤ q/2)
include even hp hl

theorem bin_avg (b : Word q) (neg : Bool) (u : Word p) :
    avg (fun x : Word q => value (p:=p) (q:=q) (b,neg,u,x)) =
    if u.val < q then bin b neg u.val * 2^debit p q else 0 := by
  by_cases hi : u.val < q
  · rw [if_pos hi]
    let f := fun j => if allowed q neg (2^u.val+j) then
      (contribution b (residue q neg (2^u.val+j)):ℂ) else 0
    have hh (x : Word q) :
        value (p:=p) (q:=q) (b,neg,u,x) = f (x.val%2^u.val) * 2^debit p q * 2^u.val := by
      have hv := value_eq even hp (by omega) (p:=p) (q:=q) (b,neg,u,x) hi
      exact (div_eq_iff (by norm_num)).mp ((div_eq_iff (by norm_num)).mp hv)
    simp only [hh,avg_last]
    rw [low_avg hi.le f]
    unfold bin
    rw [mul_right_comm,div_mul_cancel₀ _ (by norm_num)]
  · simp [value,mass,valid,level,hi,avg_constant]

theorem sign_avg (hq : q ≤ 2^p) (b : Word q) (neg : Bool) :
    avg (fun x : Word p × Word q => value (p:=p) (q:=q) (b,neg,x)) =
    (∑ i ∈ range q, bin b neg i) * 2^debit p q / 2^p := by
  rw [avg_pairs]
  simp only [bin_avg even hp hl]
  rw [full_avg (fun i => if i < q then bin b neg i * 2^debit p q else 0),
    shorter (fun i => bin b neg i * 2^debit p q) hq,sum_mul]

theorem column_avg (hq : q ≤ 2^p) (b : Word q) :
    avg (fun x : Bool × Word p × Word q => value (p:=p) (q:=q) (b,x)) =
      (column b:ℂ) * 2^gain p q := by
  have he : debit p q = gain p q + p + 1 := by unfold gain debit;omega
  have hs : (column b:ℂ) = ∑ neg : Bool, ∑ i ∈ range q, bin b neg i := by
    rw [column,signed q (by omega) _ (zero b)]
    simp [bin,apply_ite Complex.ofReal]
  rw [avg_pairs]
  simp only [sign_avg even hp hl hq]
  rw [avg,Fintype.card_bool,Nat.cast_ofNat,←sum_div,←sum_mul,←hs,he,pow_succ,pow_add]
  field_simp

theorem expectation (hq : q ≤ 2^p) :
    avg (value (p:=p) (q:=q)) / 2^gain p q = loss q := by
  rw [avg_pairs]
  simp only [column_avg even hp hl hq]
  rw [avg_last,mul_div_cancel_right₀ _ (by norm_num),avg_words,loss_eq]
  push_cast
  rfl

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
