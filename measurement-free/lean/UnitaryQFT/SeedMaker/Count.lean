import UnitaryQFT.SeedMaker.Pool

/-! At most exponentially many trials in the seed width. Only the two short lists pay a logarithmic factor per instruction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}

open Bootstrap Search
variable {f : Family}


theorem flat_bound {A B : Type} {v : A → List B} {l : List A}
    (h : ∀ i ∈ l, (v i).length ≤ b) : (l.flatMap v).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))) (h i (by simp))

theorem rows {n g v : ℕ} (h : n+1 ≤ 2^v) :
    (enumerate n g).length ≤ 2^((2*v)*g) := by
  have ha : (alphabet n).length+1 ≤ 2^(2*v) := by
    rw [pow_mul']
    exact (alphabet_bound n).trans (Nat.pow_le_pow_left h _)
  induction g with
  | zero => simp [enumerate]
  | succ g ih =>
    rw [enumeration_size,Nat.mul_succ,pow_add,mul_comm (2^_)]
    have hh := Nat.mul_le_mul ha ih
    rw [Nat.succ_mul] at hh
    have he : 1 ≤ (enumerate n g).length := List.length_pos_of_mem
      ((mem_enumerate (g:=g) ([] : List (Gate n))).mpr (by simp))
    exact (Nat.add_le_add_left he _).trans hh

def costRate (k : ℕ) := 2*(k+1)*k

namespace Width
variable (q : Width z w h n t m)
include q

theorem lists {u g k : ℕ} (hu : u ≤ k*h) (hg : g ≤ k*h) :
    (enumerate u g).length ≤ 2^(costRate k*w) := by
  have hw : u+1 ≤ 2^(k+t) := by
    rw [pow_add,q.split.bits]
    have hs := Nat.mul_le_mul_left k q.size
    have hx := Nat.mul_le_mul_right w (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
    rw [Nat.succ_mul] at hx
    have := q.positive
    omega
  apply (rows hw).trans
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2*(k+t)*(k*h) := Nat.mul_le_mul_left _ hg
    _ = 2*k*(k*h+t*h) := by ring
    _ ≤ 2*k*(k*w+w) := by
      have ht := q.few_bits
      rw [add_mul] at ht
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left k q.size) (by omega))
    _ = _ := by unfold costRate;ring

theorem smaller (B : ℕ) :
    (shorter (B*(2*h))).length ≤ 2^((2*B+costRate (2*B))*w) := by
  refine (flat_bound (b:=2^(costRate (2*B)*w)) ?_).trans ?_
  · intro j hj
    rw [List.length_map]
    have he : B*(2*h) = 2*B*h := by ring
    exact q.lists ((Nat.le_of_lt_succ (List.mem_range.mp hj)).trans_eq he) (le_of_eq he)
  · rw [List.length_range,add_mul (2*B),pow_add]
    apply Nat.mul_le_mul_right
    refine le_trans ?_ (show 2*B*w+1 ≤ 2^(2*B*w) from Nat.lt_two_pow_self)
    exact Nat.succ_le_succ (le_trans (by ring_nf;exact le_refl _ : B*(2*h) ≤ 2*B*h)
      (Nat.mul_le_mul_left _ q.size))

def scriptRate (R : ℕ) := 210+10*Small.unitCost R

omit q in
theorem script_pos (R : ℕ) : 1 ≤ scriptRate R := by unfold scriptRate;omega

theorem scripts_bound (R : ℕ) :
    (scripts w h t m R).length ≤ 2^(costRate (scriptRate R)*w) := by
  have hw := Small.trial_width q.split q.light
  have hp := q.positive.1
  apply q.lists
  · rw [scriptRate,add_mul,mul_assoc]
    omega
  · rw [Small.limit,scriptRate,add_mul,mul_assoc]
    omega

end Width

def rate (f : Family) :=
  2*f.C+costRate (2*f.C)+costRate (Width.scriptRate f.R)+128+4

theorem trials (q : f.Valid s w h n t m) :
    (tries q).length ≤ 2^(rate f*w) := by
  let A := 2*f.C+costRate (2*f.C)
  let B := costRate (Width.scriptRate f.R)
  have he : rate f*w = A*w+(B*w+(128*w+4*w)) := by unfold rate A B; ring
  rw [he,pow_add,pow_add _ (B*w),pow_add _ (128*w)]
  apply le_trans _ (Nat.mul_le_mul_right _ (q.smaller f.C))
  apply flat_bound
  intro X _
  apply le_trans _ (Nat.mul_le_mul_right _ (q.scripts_bound f.R))
  apply flat_bound
  intro gs _
  have ht : (tables w).length = 2^(128*w) := by simp [tables]
  rw [←ht]
  apply flat_bound
  intro T _
  rw [List.length_map,List.length_range]
  exact Nat.pow_le_pow_right (by decide) q.precision

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
