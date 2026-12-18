import LinearQFT.Factory.Round
import LinearQFT.Quantum.Wiring

/-! The wire groupings in Figure 4 relabel qubits without acting on them. -/

noncomputable section
namespace LinearQFT.Factory
open Resource Matrix

def splitFirst (p k : ℕ) : Wires p (k+1) ≃ Pair p × Wires p k :=
  (Fin.consEquiv (fun _ : Fin (k+1) => Pair p)).symm

theorem clean_apply (p k : ℕ) (z : Wires p k) :
    clean p k z = ∏ i, choi p (z i) := rfl

theorem clean_first (p k : ℕ) :
    perm (splitFirst p k) *ᵥ clean p (k+1) = pairKet (choi p) (clean p k) := by
  funext z
  obtain ⟨u,rfl⟩ := (splitFirst p k).surjective z
  rw [perm_apply, Equiv.symm_apply_apply, clean_apply, Fin.prod_univ_succ]
  rfl

def splitAt (p m j k : ℕ) (e : m = j+k) : Wires p m ≃ Wires p j × Wires p k :=
  (Equiv.arrowCongr ((finCongr e).trans finSumFinEquiv.symm) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem clean_split (p m j k : ℕ) (e : m = j+k) :
    perm (splitAt p m j k e) *ᵥ clean p m = pairKet (clean p j) (clean p k) := by
  funext z
  obtain ⟨u,rfl⟩ := (splitAt p m j k e).surjective z
  rw [perm_apply, Equiv.symm_apply_apply, clean_apply]
  let r := finSumFinEquiv.trans (finCongr e).symm
  rw [← r.prod_comp (fun i => choi p (u i)), Fintype.prod_sum_type]
  rfl

/-- Half of the batch is delivered to the consumer. Each of the two
check registers receives one quarter. -/
def splitBatch (p h : ℕ) : Wires p (4*h) ≃ Wires p (2*h) × Checks p h :=
  (splitAt p (4*h) (2*h) (2*h) (by omega)).trans
    (Equiv.prodCongr (Equiv.refl _) (splitAt p (2*h) h h (by omega)))

theorem clean_batch (p h : ℕ) :
    perm (splitBatch p h) *ᵥ clean p (4*h) = pairKet (clean p (2*h)) (seeds p h) := by
  funext ⟨x,y⟩
  let e := splitAt p (4*h) (2*h) (2*h) (by omega)
  let f := splitAt p (2*h) h h (by omega)
  have he := congrFun (clean_split p (4*h) (2*h) (2*h) (by omega)) (x, f.symm y)
  have hf := congrFun (clean_split p (2*h) h h (by omega)) y
  rw [perm_apply] at he hf
  rw [perm_apply]
  change clean p (4*h) (e.symm (x, f.symm y)) = _
  exact he.trans (congrArg (fun z => clean p (2*h) x * z) hf)

end LinearQFT.Factory
