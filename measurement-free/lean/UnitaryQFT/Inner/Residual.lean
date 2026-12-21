import UnitaryQFT.Series.Circuit

/-! Instantiate the sampler on the omitted pairs of bits. The power-of-two widths allow uniformly sampled addresses to index both words directly. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Series Product.Cyclic.Fixed
variable {w h n t m s : ℕ}


noncomputable def tailParts (w h t : ℕ) : Parts (Shift w) t where
  onBit u pos := omits w h pos.1.val pos.2.val && bit u.1 pos.1.val && bit u.2 pos.2.val
  places pos := gap w pos.1.val pos.2.val

theorem parts_eq (ht : 2^t = w) (hc : n*h = w) (hh : 0 < h) (u : Shift w) :
    (tailParts w h t).value u = omitted h n u := by
  rw [omitted_expand hh hc,Parts.value,Fintype.sum_prod_type]
  have he (f : ℕ → ℝ) : ∑ i : Word t, f i.val = ∑ i : Fin w, f i.val := by
    rw [Parts.word_sum,Fin.sum_univ_eq_sum_range f,ht]
  exact (he (fun i => ∑ j : Word t, term h u i j.val)).trans
    (sum_congr rfl fun i _ => he (term h u i.val))

structure Split (w h n t m : ℕ) : Prop where
  total : n*h = w
  bits : 2^t = w
  degrees : 2^m = 8*n
  long : 32*(t+2) ≤ h
  halves : 2 ∣ h

namespace Split

variable (q : Split w h n t m)

include q

theorem positive : 0 < h ∧ 0 < w ∧ 0 < n := by
  have hw : 0 < w := q.bits ▸ (by positivity : 0 < (2:ℕ)^t)
  have := q.total
  exact ⟨by nlinarith,hw,by nlinarith⟩

theorem used : 2^m ≤ w ∧ m ≤ t ∧ logSize w = t+1 := by
  have hs : 2^m ≤ w := by
    rw [q.degrees,←q.total,mul_comm 8]
    exact Nat.mul_le_mul_left n (by have := q.long;omega)
  refine ⟨hs,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans_eq q.bits.symm),?_⟩
  rw [logSize,←q.bits,←pow_succ',Nat.clog_pow _ _ (by decide)]

theorem enough : (tailParts w h t).Enough w m (h/2) := by
  obtain ⟨hc,hm,hl⟩ := q.used
  have hd := q.long
  refine ⟨by omega,?_,?_,hc⟩
  · intro x i hi
    simp only [tailParts,Bool.and_eq_true] at hi
    have := gap_large q.positive.1 hi.1.1
    simp only [tailParts,hl]; omega
  · rw [q.degrees,←q.total]
    have he := Nat.mul_div_cancel' q.halves
    nlinarith only [congrArg (n*·) he]

theorem width : bitsUsed w t m ≤ 64*w := by
  obtain ⟨_,hm,hl⟩ := q.used
  have hh : (32*(t+2))*n ≤ w := (Nat.mul_le_mul_right _ q.long).trans_eq
    ((mul_comm _ _).trans q.total)
  have ht := Nat.lt_two_pow_self (n:=t)
  rw [q.bits] at ht
  unfold bitsUsed
  rw [hl,q.degrees]
  ring_nf at hh ⊢
  omega

end Split

end Inner

end UnitaryQFT.Preprocessing.Wired
