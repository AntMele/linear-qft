import HexagonV2.Simulation.Device

/-!
# Composing subroutines with separate work registers

The first subroutine acts on A and B. The second may act on both
registers and has its own private workspace W. Each joint error enters
the final bound once, even if the first work register contains leakage.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {w : W} {b : B} {U : Sq (A × B)} {V : Sq ((A × B) × W)} {F : Sq A} {d e : ℝ}

omit [Fintype W] in
theorem init_group (b : B) (w : W) : init A (b,w) =
    (init (A × B) w * init A b).submatrix (Equiv.prodAssoc A B W).symm (Equiv.refl A) := by
  ext ⟨i,c,u⟩ j
  rw [submatrix_apply]
  change _ = (init (A × B) w * init A b) ((i,c),u) j
  simp [init,appendKet,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]
  split_ifs <;> simp_all

theorem narrow (hv : Sim w V U e) (hu : Sim b U F d) :
    Sim (b,w) (regroup V) F (e+d) := by
  let a := Equiv.prodAssoc A B W
  let J := init (A × B) w * init A b
  have he : Near (V * J) (J * F) (e+d) := by
    have h := chain (pre (init_iso b) hv.error)
      (by rw [Matrix.mul_assoc]; exact post (init_iso w) hu.error :
        Near (init (A × B) w * U * init A b) (init (A × B) w * (init A b * F)) d)
    simpa only [J,Matrix.mul_assoc] using h
  refine ⟨regroup_iso hv.actual,hu.ideal,add_nonneg hv.nonneg hu.nonneg,?_⟩
  have hg : regroup V = V.submatrix a.symm a.symm := by ext; rw [regroup,reorder_entry]; rfl
  rw [hg,init_group]
  convert he.coords a.symm (Equiv.refl A) using 1
  · exact Matrix.submatrix_mul_equiv V J a.symm a.symm (Equiv.refl A)

def Device.seq (D E : Device A) : Device A :=
  Device.ofMatrix (D.blank,E.blank)
    (regroup (extendLeft D.Work E.unitary * onLeft D.unitary E.Work))

theorem Device.seq_correct {D E : Device A} {G : Sq A}
    (h : D.implements F d) (k : E.implements G e) : (D.seq E).implements (G * F) (d+e) := by
  rw [add_comm]
  exact Device.ofMatrix_implements
    (narrow (((Device.sim k).left D.Work).before h.actual) ((Device.sim h).after k.ideal))

end HexagonV2.Simulation
