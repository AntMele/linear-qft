import UnitaryQFT.Crossing.Mismatch

/-! We use positive displacements below the midpoint and negative displacements up to and including it. Each bin starts at a power of two. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


def allowed (q : ℕ) (neg : Bool) (d : ℕ) : Prop :=
  if neg then 2*d ≤ 2^q else 2*d < 2^q

instance (q : ℕ) (s : Bool) (d : ℕ) : Decidable (allowed q s d) := by
  unfold allowed
  exact inferInstance

def residue (q : ℕ) (neg : Bool) (d : ℕ) := if neg then 2^q-d else d

theorem admissible {x : Bool} (hd : allowed q x d) : 2*d ≤ 2^q := by
  unfold allowed at hd
  split at hd <;> omega

theorem bins {A : Type} [AddCommMonoid A] (q : ℕ) (f : ℕ → A) :
    (∑ i ∈ range q, ∑ x ∈ range (2^i), f (2^i+x)) =
      ∑ t ∈ range (2^q-1), f (t+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : 0 < 2^q := by positivity
    rw [sum_range_succ,ih,show 2^(q+1)-1 = 2^q-1+2^q by rw [pow_succ];omega,
      sum_range_add]
    congr 1
    exact sum_congr rfl fun x _ => congrArg f (by omega)

theorem shorter {A : Type} [AddCommMonoid A] (f : ℕ → A) (hn : m ≤ n) :
    (∑ i ∈ range n, if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem signed {A : Type} [AddCommMonoid A] (q : ℕ) (hq : 0 < q)
    (f : ℕ → A) (hf : f 0 = 0) :
    (∑ j ∈ range (2^q), f j) = ∑ neg : Bool, ∑ i ∈ range q, ∑ x ∈ range (2^i),
      if allowed q neg (2^i+x) then f (residue q neg (2^i+x)) else 0 := by
  let L := 2^(q-1)
  have he : 2^q = L+L := by
    have := pow_succ (2:ℕ) (q-1)
    rw [Nat.sub_add_cancel hq] at this
    unfold L;omega
  have hp : 0 < L := by unfold L;positivity
  have ha := bins q (fun d => if allowed q false d then f (residue q false d) else 0)
  have hb := bins q (fun d => if allowed q true d then f (residue q true d) else 0)
  rw [Fintype.sum_bool,ha,hb,add_comm]
  conv_lhs => rw [he,sum_range_add]
  congr 1
  · have hh : L-1+1 = L := by omega
    have hz := sum_range_succ' f (L-1)
    rw [hh,hf,add_zero] at hz
    rw [hz,←shorter (fun d => f (d+1)) (by omega : L-1 ≤ 2^q-1)]
    refine sum_congr rfl fun i _ => ?_
    simp only [residue,allowed,Bool.false_eq_true,if_false]
    split_ifs <;> first | rfl | omega
  · rw [←sum_range_reflect (fun j => f (L+j)) L,
      ←shorter (fun i => f (L+(L-1-i))) (by omega : L ≤ 2^q-1)]
    refine sum_congr rfl fun i _ => ?_
    simp only [residue,allowed,if_true]
    split_ifs <;> first | rfl | omega | exact congrArg f (by omega)

end Crossing

end UnitaryQFT.Preprocessing.Wired
