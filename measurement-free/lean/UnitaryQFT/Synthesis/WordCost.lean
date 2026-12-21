import UnitaryQFT.Synthesis.WordLayers

/-! One batch suffices for all the couplings in either layer. Use
one projection for the odd layer and another for the even layer. -/
noncomputable section
namespace UnitaryQFT.WordLayers
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

variable {q k g h : ℕ} {d e : ℝ} {f : W q k → W q k}

def inputs (f : W q k → W q k) (x : W q k × W q k) : Args q (k+1) :=
  (fun i => ((x.1 i).val : Word (2*q)),
   fun i => ((clearLow (f x.2 i)).val : Word (2*q)))

theorem inputs_proj (hf : Projection f) : Projection (inputs f) := by
  have slice (i : Fin (k+1)) : Projection (fun x : W q k => x i) :=
    fun j => Or.inr ⟨(i,j),fun _ => rfl⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ((Projection.widen q (2*q)).comp ((slice i).comp Projection.fst)) j
  · exact ((Projection.widen q (2*q)).comp ((clearLow_proj q).comp
      ((slice i).comp (hf.comp Projection.snd)))) j

theorem phases_eq (he : q/2+q/2 = q) (f : W q k → W q k) :
    phases f = pull (inputs f) (products q (k+1)) := by
  unfold pull phases products
  congr 1
  funext x
  rw [diagonal_apply_eq, Batch.ideal_product]
  refine prod_congr rfl fun i _ => ?_
  dsimp only [inputs, high]
  conv_rhs => rw [← Nat.cast_mul, χ_nat, clearLow_val]
  push_cast
  congr 1
  have hp : (2:ℝ)^q = 2^(q/2) * 2^(q/2) := by rw [← pow_add, he]
  rw [two_mul, pow_add, hp]
  field_simp

theorem phases_iso (f : W q k → W q k) : IsIso (phases f) := by
  apply diagonal_iso
  intro i
  simp [norm_prod, norm_turn]

theorem transforms_iso (q k : ℕ) : IsIso (transforms q k) :=
  parallel_iso (fun _ => qft_iso _)

theorem layer_cost (he : q/2+q/2 = q) (hf : Projection f)
    (ht : ApproxBlock (transforms q k) g d)
    (hp : ApproxBlock (products q (k+1)) h e) :
    ApproxBlock (layer f) (2*g + h + 12*(q*(k+1))) (2*d+e) := by
  have hφ : ApproxBlock (phases f) (h + 12*(q*(k+1))) e := by
    obtain ⟨U,hu,hp⟩ := hp
    rw [phases_eq he]
    have hc := pull_compiles (inputs_proj hf) hu
    rw [args_width, ← Nat.mul_assoc] at hc
    exact ⟨_,hc,(pull_error _ _ _).trans hp⟩
  have ha := ht.left (W q k)
  exact ((ha.adjoint.mul hφ (iso_op_le (phases_iso _))).mul ha
    (iso_op_le ((transforms_iso _ _).onLeft _))).mono (by omega) (by linarith)

theorem final_cost (ht : ApproxBlock (transforms q k) g d) :
    ApproxBlock (finalWords q k) (g+g) (d+d) := by
  have ha := ht.left (W q k)
  have hb : ApproxBlock (onRight (W q k) (transforms q k)) g d :=
    ha.view (Wiring.comm _ _)
  rw [final_eq]
  exact (hb.mul ha (iso_op_le ((transforms_iso _ _).onLeft _))).view (odd_wire q k)

/-- All overhead outside the six banks of word transforms and the two
product layers costs at most 18P, including the comparison registers. -/
theorem cost (he : q/2+q/2 = q) (ht : ApproxBlock (transforms q k) g d)
    (hp : ApproxBlock (products q (k+1)) h e) :
    ApproxBlock (comparisonBlock q k) (6*g + 2*h + 18*(q*(2*(k+1)))) (6*d+2*e) := by
  have ho := (layer_cost (f:=id) he (Projection.self _) ht hp).view (odd_wire q k)
  have hn := (layer_cost he next_proj ht hp).view (even_wire q k)
  rw [← odd_eq] at ho
  rw [← even_eq] at hn
  exact (approx_comparisons he ho hn (final_cost ht)).mono (by nlinarith) (by linarith)

end UnitaryQFT.WordLayers
