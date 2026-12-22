import HexagonV2.Depth.Layer

/-! # Forward and backward light cones, with no bound on workspace -/
noncomputable section
namespace HexagonV2
open Matrix Finset UnitaryQFT.Preprocessing UnitaryQFT.Precision
open LinearQFT (Sq)

variable {ι : Type} {w : ℕ}

namespace Model
variable (M : Model ι w) {ls : List (List ι)}

/-- In d layers an observable on r wires needs at most (2^d − 1)r
gates. The same selection works for every observable on those wires. -/
theorem backward (hl : ∀ l ∈ ls, M.layer l) (S : Finset (Fin w)) :
    ∃ (T : Finset (Fin w)) (k : List ι),
      k.length + S.card ≤ 2^ls.length * S.card ∧
      T.card ≤ 2^ls.length * S.card ∧
      T.card ≤ S.card + M.pairs ls.flatten ∧
      ∀ O, Supported S O →
        Supported T (M.pull ls.flatten O) ∧ M.pull ls.flatten O = M.pull k O := by
  induction ls with
  | nil =>
    exact ⟨S,[],by simp,by simp,by simp [pairs],fun _ h => ⟨by simpa,rfl⟩⟩
  | cons l ls ih =>
    obtain ⟨T,k,hk,ht,hp,ha⟩ := ih (fun t h => hl t (List.mem_cons_of_mem _ h))
    obtain ⟨R,j,_,hj,hr,hc,hb⟩ := M.one_layer (hl l (by simp)) T
    have hj' := hj.trans (card_le_card inter_subset_left)
    refine ⟨R,j ++ k,?_,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,pow_succ',mul_assoc]
      omega
    · rw [List.length_cons,pow_succ',mul_assoc]
      omega
    · have eq : M.pairs (l ++ ls.flatten) = M.pairs l + M.pairs ls.flatten := by
        simp [pairs]
      rw [List.flatten_cons,eq]; omega
    · intro O ho
      obtain ⟨hs,he⟩ := ha O ho
      obtain ⟨hu,hv⟩ := hb _ hs
      rw [List.flatten_cons,pull_append,pull_append]
      exact ⟨hu,hv.trans (by rw [he])⟩

/-- A common set of affected outputs for all changes on S. Reversing
the layers lets us use exactly the same support argument in both directions. -/
theorem forward (hl : ∀ l ∈ ls, M.layer l) (S : Finset (Fin w)) :
    ∃ T : Finset (Fin w),
      T.card ≤ 2^ls.length * S.card ∧ T.card ≤ S.card + M.pairs ls.flatten ∧
      ∀ O, Supported S O → Supported T (M.eval ls.flatten * O * (M.eval ls.flatten)ᴴ) := by
  let rev := ls.reverse.map List.reverse
  have hr : ∀ l ∈ rev, M.adjoint.layer l := by
    intro l h
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp h
    exact M.reverse_layer (hl _ (List.mem_reverse.mp hl'))
  have he : rev.flatten = ls.flatten.reverse := by
    simp [rev,List.reverse_flatten]
  obtain ⟨T,_,_,ht,hp,ha⟩ := M.adjoint.backward hr S
  rw [he,reverse_pairs] at hp
  refine ⟨T,by simpa [rev] using ht,hp,?_⟩
  intro O ho
  have h := (ha O ho).1
  rwa [pull,he,reverse_eval,conjTranspose_conjTranspose] at h

end Model

/-- The selected list uses the original alphabet and the original wires. -/
theorem prune {l : List (Gate w)} {d : ℕ} (h : Scheduled l d) (i : Fin w) :
    ∃ k : List (Gate w), k.length + 1 ≤ 2^d ∧
      (run l)ᴴ * probeAt i * run l = (run k)ᴴ * probeAt i * run k := by
  obtain ⟨ls,rfl,hl,hd⟩ := h
  obtain ⟨_,k,hk,_,_,ha⟩ := (discreteModel w).backward (ls := ls) hl {i}
  have eq := (ha _ (probe_support i)).2
  simp only [card_singleton,mul_one] at hk
  exact ⟨k,hk.trans (Nat.pow_le_pow_right (by decide) hd),
    by simpa only [Model.pull,discrete_eval] using eq⟩

end HexagonV2
