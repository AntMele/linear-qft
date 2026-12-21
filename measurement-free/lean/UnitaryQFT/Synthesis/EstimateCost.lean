import UnitaryQFT.Synthesis.ScanHit
import UnitaryQFT.Synthesis.ApproxErase

/-! Gate accounting for the estimator. All copies of the truncated
transform may share a phase-gradient register. Its error is charged
once for the whole layer. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Twirl Subword Dyadic Shifts
open scoped Matrix.Norms.L2Operator

variable {q k w g c : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem uniform_cost (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) :
    Gates 3 (parallel (fun _ : I => wordHadamards q)) (Fintype.card I * q) 0 := by
  let e := (Fintype.equivFin I).symm
  let r := Equiv.arrowCongr e.symm (Equiv.refl (Word q))
  have hr : Wiring r := by
    rintro ⟨i,j⟩
    exact ⟨(e i,j),fun _ => rfl⟩
  have he : parallel (fun _ : I => wordHadamards q) =
      (parallel (fun _ : Fin (Fintype.card I) => wordHadamards q)).submatrix r r := by
    ext x y
    exact (Equiv.prod_comp e (fun i => wordHadamards q (x i) (y i))).symm
  rw [he]
  exact (Gates.array _ (fun _ => wordHadamards_gates q)).view hr

theorem spread_cost {G : Matrix I (Fin k) ℤ} (h : Batch.Network Gᵀ c) (q : ℕ) :
    let b := shearBudget q c k + Fintype.card I * q
    Gates 3 (spread G q) b b := by
  have hs := (network_gates h q).2.view (Wiring.comm _ _)
  rw [move_view,Fintype.card_fin] at hs
  exact (hs.mul ((uniform_cost I q).right _)).mono le_rfl (by omega)

theorem estimate_cost {G : Matrix I (Fin k) ℤ} (h : Batch.Network Gᵀ c) (hw : 0 < w)
    (ht : ApproxBlock (parallel (fun _ : I => (truncated q w)ᴴ)) g (1/2560)) :
    IsIso (estimate G q w) ∧ ApproxBlock (estimate G q w)
      (g+(shearBudget q c k+Fintype.card I*q)) (1/2560) := by
  have hs := spread_cost h q
  have hi : IsIso (truncated q w)ᴴ := isIso_gram _ (by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mul_eq_one_comm.mp (truncated_gram q hw))
  have hb : ApproxBlock (onRight (Words q k) (parallel (fun _ : I => (truncated q w)ᴴ)))
      g (1/2560) := (ht.left _).view (Wiring.comm _ _)
  exact ⟨((parallel_iso (fun _ : I => hi)).onRight _).mul hs.iso,
    (hb.mul (.of_gate hs) (iso_op_le hs.iso)).mono (by simp) (by simp)⟩

end UnitaryQFT.Readout
