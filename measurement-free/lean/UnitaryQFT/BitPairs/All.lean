import UnitaryQFT.BitPairs.Windows

/-! Each output bit belongs to a unique short interval. Reversing the input ensures that the pairs below the cutoff stay in the corresponding double interval. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


theorem intervals (n G : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (n*G), f i = ∑ u ∈ range n, ∑ i ∈ range G, f (u*G+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

noncomputable def shortBlock (q F G : ℕ) (x y : Word P) (u : ℕ) :=
  block q F true G (2*G) (fun j => reverseBit x (u*G+j)) (fun k => bit y (u*G+k))

theorem local_eq (hq : 0 < q) (ha : q ∣ G) (hf : F ≤ G) (hp : n*G = P)
    (x y : Word P) :
    block q F true P P (reverseBit x) (bit y) = ∑ u : Fin n, shortBlock q F G x y u.val := by
  rw [Fin.sum_univ_eq_sum_range (shortBlock q F G x y)]
  unfold block
  conv_lhs => arg 1;rw [←hp]
  rw [intervals]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i hi => ?_
  exact row hq (dvd_mul_of_dvd_right ha u) hf (mem_range.mp hi) x y

theorem residual_eq (he : q/2+q/2=q) (hq : 0 < q) (ha : q ∣ G) (hf : F ≤ G)
    (hp : n*G=q*r) (x y : Word (q*r)) :
    (∑ u : Fin n, shortBlock q F G x y u.val) +
      block q F false (q*r) (q*r) (reverseBit x) (bit y) = (residual q r x y:ℂ) := by
  rw [←local_eq hq ha hf hp,←BitPairs.split,sum_pairs he hq]

def size (p : ℕ) := 2^Select.smallWidth p
def cut (p : ℕ) := 2^Select.cutoff p
def intervalsOf (p : ℕ) := 2^Aligned.levelOf p

theorem cut_le (p : ℕ) : cut p ≤ size p :=
  Nat.pow_le_pow_right (by decide) (by unfold Select.smallWidth;omega)

theorem specialized {c : Compact.Machine} (h : Aligned.Ready c p)
    (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p) (x y : Word (q*r)) :
    (∑ u : Fin (intervalsOf p), shortBlock q (cut p) (size p) x y u.val) +
      block q (cut p) false (q*r) (q*r) (reverseBit x) (bit y) = (residual q r x y:ℂ) := by
  subst q
  exact residual_eq (Dyadic.word_even _) (by unfold Dyadic.wordWidth;positivity)
    (Aligned.word_divides h) (cut_le _) (by rw [hp,intervalsOf,←pow_add,h.blocks.split]) x y

end BitPairs

end UnitaryQFT.Preprocessing.Wired
