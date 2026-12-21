import UnitaryQFT.Synthesis.ArrayBound
import UnitaryQFT.Synthesis.LabelPrepare

/-! Appendix I. A product layer and an operation that erases the
input labels suffice for the simultaneous word transforms. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit Finset Twirl Shifts
open scoped Matrix.Norms.L2Operator

variable {q k g b r p : ℕ}

theorem LocalPhaseBound.layer {N : ℕ} (h : LocalPhaseBound N g)
    (hq : 1 ≤ q) (hle : q ≤ N) (r : ℕ) :
    ApproxBlock (productLayer q r) (r*(g*q)) (r * (1/(2:ℝ)^q)) := by
  have hi : IsIso (phasePair (full q)) := diagonal_iso fun _ => norm_turn _
  have hx := (h.block hq hle).copies hi r
  rw [pair_array] at hx
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
    hx.view (separate_wire r (Word q) (Word q)).symm

theorem ProductPhaseBound.layer (h : ProductPhaseBound g) (hq : 1 ≤ q) (r : ℕ) :
    ApproxBlock (productLayer q r) (r*(g*q)) (r * (1/(2:ℝ)^q)) :=
  (h.localize q).layer hq le_rfl r

namespace Dyadic
abbrev Words (q r : ℕ) := Fin r → Word q

/-- The output is on the first register. Only the action on the
subspace spanned by the labeled Fourier states is prescribed. -/
def Erases (q r b : ℕ) : Prop :=
  ∃ E : Sq (Words q r × Words q r), Compiles E b ∧
    ‖E * labeled q r - init (Words q r) (zeros (Words q r)) * copies r (qft q)‖ ≤ 1/320

theorem words_of_erasure (he : Erases q r b)
    (hp : ApproxBlock (productLayer q r) g (1/320)) :
    ApproxBlock (copies r (qft q)) (b+g+2*(r*q)) (1/160) := by
  obtain ⟨E,hE,her⟩ := he
  let A := Words q r
  let J := init A (zeros A)
  let H := onRight A (copies r (wordHadamards q))
  have hg : Gates 3 H (r*q) 0 :=
    (Gates.array (fun _ : Fin r => wordHadamards q) (fun _ => wordHadamards_gates q)).right A
  have hH : Compiles H (r*q) := by simpa using Compiles.of_gate hg
  have h₀ : ApproxBlock E b 0 := ⟨E,hE,by simp⟩
  have h₁ : ApproxBlock H (r*q) 0 := ⟨H,hH,by simp⟩
  have hd : IsIso (productLayer q r) :=
    diagonal_iso (fun z => norm_χ (z.1 ⬝ᵥ z.2))
  obtain ⟨Z,hZ,hz⟩ := ((h₀.mul hp (iso_op_le hd)).mul h₁ (iso_op_le hg.iso)).hide
  have hj : IsIso J := init_iso _
  have hn : ‖Jᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact iso_op_le hj
  refine ⟨Z,hZ.mono (by simp only [Words,width_array,width_word,Fintype.card_fin]; omega),?_⟩
  have hw : zeroBlock J (E * productLayer q r * H) - copies r (qft q) =
      Jᴴ * (E * labeled q r - J * copies r (qft q)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Jᴴ J, hj.gram, one_mul, ← labeled_eq]
    simp only [zeroBlock,H,J,A,Words,Matrix.mul_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub Z (zeroBlock J (E * productLayer q r * H)) (copies r (qft q))).trans
  rw [hw]
  refine le_trans (add_le_add hz ((l2_opNorm_mul _ _).trans ?_))
    (show (0:ℝ)+1/320+0+1*(1/320) ≤ 1/160 by norm_num)
  exact mul_le_mul hn her (by positivity) (by norm_num)

end Dyadic
end UnitaryQFT
