import HexagonV2.Gates.Layers

/-!
# Deciding whether a gate list fits in a depth budget

Each layer takes the longest initial segment with disjoint wires.
This choice is complete for the fixed gate order. If a legal first
layer ends earlier, dropping the additional gates preserves legality
of the remaining layers.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

variable {xs : List (Gate w)}

private instance (xs : List (Gate w)) : Decidable (Legal xs) := by
  unfold Legal
  infer_instance

/-- Return the greatest prefix length at most k whose wires are disjoint. -/
def cutLength (xs : List (Gate w)) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Legal (xs.take (k+1)) then k+1 else cutLength xs k

theorem cut_legal (xs : List (Gate w)) (k : ℕ) :
    Legal (xs.take (cutLength xs k)) := by
  induction k with
  | zero => simp [cutLength, Legal]
  | succ k ih =>
    rw [cutLength]
    split <;> assumption

theorem cut_maximal (hi : i ≤ k) (hl : Legal (xs.take i)) :
    i ≤ cutLength xs k := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [cutLength]
    split
    · exact hi
    · by_cases eq : i = k+1
      · subst i; contradiction
      exact ih (by omega)

/-- Greedily build at most d layers, maintaining the given gate order. -/
def arrange (xs : List (Gate w)) : ℕ → List (List (Gate w))
  | 0 => []
  | d+1 =>
    if xs = [] then []
    else
      let k := cutLength xs xs.length
      xs.take k :: arrange (xs.drop k) d

theorem arrange_spec (xs : List (Gate w)) (d : ℕ) :
    (∀ y ∈ arrange xs d, Legal y) ∧ (arrange xs d).length ≤ d := by
  induction d generalizing xs with
  | zero => simp [arrange]
  | succ d ih =>
    rw [arrange]
    split
    · simp
    · let k := cutLength xs xs.length
      obtain ⟨hl,hd⟩ := ih (xs.drop k)
      refine ⟨?_,Nat.succ_le_succ hd⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact cut_legal _ _
      · exact hl y hy

private theorem suffix_schedule (ls : List (List (Gate w))) (i : ℕ)
    (hl : ∀ y ∈ ls, Legal y) : Scheduled (ls.flatten.drop i) ls.length := by
  induction ls generalizing i with
  | nil => exact ⟨[],by simp,by simp,le_rfl⟩
  | cons y ys ih =>
    have hy := hl y List.mem_cons_self
    have hs (z) (hz : z ∈ ys) := hl z (List.mem_cons_of_mem _ hz)
    rw [List.flatten_cons,List.length_cons]
    rcases le_total i y.length with hi|hi
    · rw [List.drop_append_of_le_length hi]
      refine ⟨y.drop i :: ys,rfl,?_,rfl.le⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact List.Pairwise.drop hy
      · exact hs z hz
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [← List.drop_drop,List.drop_left]
      obtain ⟨zs,he,hz,hd⟩ := ih j hs
      exact ⟨zs,he,hz,hd.trans (Nat.le_succ _)⟩

theorem arrange_complete (h : Scheduled xs d) : (arrange xs d).flatten = xs := by
  induction d generalizing xs with
  | zero =>
    obtain ⟨ls,rfl,_,hd⟩ := h
    have he : ls = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,arrange]
  | succ d ih =>
    rw [arrange]
    split
    · subst xs; rfl
    · obtain ⟨ys,rfl,hy,hd⟩ := h
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [List.flatten_cons]
        let z := y ++ ys.flatten
        have hg : Legal (z.take y.length) := by
          rw [show z = y ++ ys.flatten by rfl,List.take_left]
          exact hy y List.mem_cons_self
        have hk : y.length ≤ cutLength z z.length :=
          cut_maximal (by simp [z]) hg
        have he : Scheduled (z.drop (cutLength z z.length)) d := by
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
          rw [hj, ← List.drop_drop, show z = y ++ ys.flatten by rfl, List.drop_left]
          obtain ⟨ls,hh,ht,hu⟩ :=
            suffix_schedule ys j (fun a ha => hy a (List.mem_cons_of_mem _ ha))
          exact ⟨ls,hh,ht,hu.trans (Nat.le_of_succ_le_succ hd)⟩
        exact (congrArg (z.take (cutLength z z.length) ++ ·) (ih he)).trans
          (List.take_append_drop _ _)

def fits (xs : List (Gate w)) (d : ℕ) : Bool := decide ((arrange xs d).flatten = xs)

theorem fits_iff : fits xs d = true ↔ Scheduled xs d := by
  rw [fits,decide_eq_true_eq]
  exact ⟨fun h => ⟨arrange xs d,h,arrange_spec _ _⟩,arrange_complete⟩

end HexagonV2.Uniform
