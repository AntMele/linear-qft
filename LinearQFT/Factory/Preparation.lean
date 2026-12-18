import LinearQFT.Factory.Execute

/-!
Lemma IV.1, the joint state of all Q delivered resources. To expose this
state, the consumer stores each delivered pair in a distinct output register.
No later round acts on a delivered register. The data-processing circuit
in Section V uses the same factory with a different consumer.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Slot Matrix Finset

variable {p Q : ℕ}

def swapOutput (p : ℕ) (i : Fin Q) : Wires p Q × Pair p ≃ Wires p Q × Pair p where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem swapOutput_product (i : Fin Q) (v : Fin Q → Ket (Pair p)) (u : Ket (Pair p)) :
    perm (swapOutput p i) *ᵥ pairKet (bundle v) u =
      pairKet (bundle (Function.update v i u)) (v i) := by
  funext ⟨z,t⟩
  rw [perm_apply]
  change (∏ j, v j (Function.update z i t j)) * u (z i) =
    (∏ j, Function.update v i u j (z j)) * v i t
  rw [← prod_erase_mul univ (fun j => v j (Function.update z i t j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => Function.update v i u j (z j)) (mem_univ i),
    Function.update_self, Function.update_self, mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by simp [Function.update_of_ne (mem_erase.mp hj).1]

def storeSlot (p : ℕ) (i : Fin Q) : Slot p (Wires p Q) :=
  ⟨(Process.single (perm (swapOutput p i))).seq (readRight _ _),
    (Process.TP.single (perm_iso _)).seq readRight_tp⟩

theorem store_action (i : Fin Q) (v : Fin Q → Ket (Pair p)) (hv : len (v i) = 1) :
    ((storeSlot p i).supplied (choi p)).act (pureState (bundle v)) =
      pureState (bundle (Function.update v i (choi p))) := by
  rw [supplied_act, pair_state]
  change ((Process.single (perm (swapOutput p i))).seq (readRight _ _)).act _ = _
  rw [Process.seq_act, Process.single_act, pure_evolve, swapOutput_product, ← pair_state,
    discard_right _ hv]

theorem store_list (l : List (Fin Q)) (v : Fin Q → Ket (Pair p)) (hv : ∀ i, len (v i) = 1) :
    (ideal (l.map (storeSlot p))).act (pureState (bundle v)) =
      pureState (bundle (fun i => if i ∈ l then choi p else v i)) := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    have hu (j : Fin Q) : len (Function.update v i (choi p) j) = 1 := by
      by_cases hj : j = i
      · subst j; rw [Function.update_self, choi_norm]
      · rw [Function.update_of_ne hj, hv]
    rw [List.map_cons, ideal, Process.seq_act, store_action i v (hv _), ih _ hu]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]

def outputs (p Q : ℕ) := (List.finRange Q).map (storeSlot p)

@[simp] theorem outputs_length (p Q : ℕ) : (outputs p Q).length = Q := by simp [outputs]

def blank (p Q : ℕ) : Ket (Wires p Q) := bundle (fun _ => basis 0)

@[simp] theorem blank_norm (p Q : ℕ) : len (blank p Q) = 1 := by simp [blank, bundle_len]

theorem ideal_outputs (p Q : ℕ) :
    (ideal (outputs p Q)).act (pureState (blank p Q)) = pureState (clean p Q) := by
  rw [outputs, blank, store_list _ _ (fun _ => len_basis _)]
  simp only [List.mem_finRange, ite_true]
  rfl

def prepared (S : Setup) (p Q : ℕ) (ε : ℝ) : Sq (Wires p Q) :=
  (S.execute ε (outputs p Q)).act (pureState (blank p Q))

theorem joint_preparation (S : Setup) (Q : ℕ) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    TraceLE (prepared S p Q ε - pureState (clean p Q)) ε := by
  have H := (S.execute_error hp hε (outputs p Q)).noRef
    (TraceLE.normalized (blank_norm p Q))
  rwa [ideal_outputs] at H

end LinearQFT.Factory
