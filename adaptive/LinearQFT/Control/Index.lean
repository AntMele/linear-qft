import LinearQFT.Control.Consumer

/-!
Accessing a job by index. The formulas include the case of a last
block of fewer than b qubits. No list of previous jobs is traversed.
-/

namespace LinearQFT.Control
open Assembly Blocks

def job (x : Span) (b r : ℕ) (odd : Bool) : Job :=
  if odd then .couple (upper (x.drop (r-b)) b (r-b)) (lower x b (r-b))
  else .transform (x.drop (r-b)) (min r b)

def atJob (x : Span) (b n k : ℕ) := job x b (n-b*(k/2)) (k.testBit 0)

def invertBlock (x : Span) (b n i : ℕ) :=
  let r := n-b*i
  reverseWord (x.drop (r-b)) (min r b)

theorem atJob_succ (x : Span) (b q k : ℕ) :
    atJob x b (b+q) (k+2) = atJob x b q k := by
  have he : (k+2)/2 = k/2+1 := by omega
  have ho : (k+2).testBit 0 = k.testBit 0 := by
    rw [Nat.testBit_zero,Nat.testBit_zero,show (k+2)%2 = k%2 by omega]
  rw [atJob,atJob,ho,he,Nat.mul_succ,add_comm (b*(k/2)),Nat.add_sub_add_left]

theorem invertBlock_succ (x : Span) (b q k : ℕ) :
    invertBlock x b (b+q) (k+1) = invertBlock x b q k := by
  simp only [invertBlock,Nat.mul_succ,add_comm (b*k),Nat.add_sub_add_left]

variable {b n L : ℕ}

theorem job_count (x : Span) (s : Layout b n L) : (jobs x s).length = copies L := by
  induction s with
  | last => rfl
  | @more q l h s ih =>
    rw [jobs,List.length_cons,List.length_cons,ih]
    have := s.dimensions.1
    unfold copies
    omega

theorem job_eq (x : Span) (s : Layout b n L) (k : ℕ) (hk : k < (jobs x s).length) :
    (jobs x s)[k] = atJob x b n k := by
  induction s generalizing k with
  | @last a h ha =>
    have h0 : k = 0 := by simp [jobs] at hk; omega
    subst k
    simp [jobs,atJob,job,Nat.sub_eq_zero_of_le ha,min_eq_left ha,Nat.testBit_zero]
  | @more q l h s ih =>
    cases k with
    | zero => simp [jobs,atJob,job,Nat.testBit_zero]
    | succ k =>
      cases k with
      | zero => simp [jobs,atJob,job,Nat.testBit_zero]
      | succ k =>
        rw [atJob_succ]
        exact ih k (by simp [jobs] at hk; omega)

theorem invert_loop (x : Span) (s : Layout b n L) :
    (List.finRange L).flatMap (fun i : Fin L => invertBlock x b n i) =
      localReversals x s := by
  induction s with
  | @last a h ha =>
    simp [List.finRange_succ,invertBlock,Nat.sub_eq_zero_of_le ha,
      min_eq_left ha,localReversals]
  | @more q l h s ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,localReversals]
    simp only [Fin.val_succ,invertBlock_succ,ih]
    simp [invertBlock]

end LinearQFT.Control
