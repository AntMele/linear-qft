import UnitaryQFT.Wired.Array

/-! The three products in the signed average use the same coefficient table. Their total number of gates and work wires is linear in the combined length of the inputs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Batch Calibration
set_option synthInstance.maxSize 2048

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {k l m C j p : ℕ}

def printLayers (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K) (j : ℕ)
    (L : Lists (side C p)) : Circuit (Encoding.Outputs I J K (side C p)) :=
  layers e v w (localList (side C p) j L.product)

theorem layers_match (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K)
    {L : Lists (side C p)} {r : Recenter.Output (side C p)}
    (h : L.Valid C) (hr : Recenter.Verified C j p L r) :
    let T := printLayers (C:=C) (p:=p) e v w j L
    Size T ((localFactor C j+98)*((k+l+m)*side C p)) ∧
    Has T (diagonal (Encoding.localProduct (fun z => r.localPhase.amplitude z.1 z.2))) ∧
    (∀ y, r.localPhase.amplitude 0 y = 1) ∧
    (∀ x y, ‖r.localPhase.amplitude x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*(2*Dyadic.wordWidth p))) := by
  obtain ⟨hg,ht,he⟩ := match_table h hr
  have h₀ := hr.base.local_block
  have hf : r.localPhase = (localMean C p j L.product).out := congrArg Prod.fst hr.original
  refine ⟨(layers_size hg e v w).mono ?_,layers_has ht e v w,?_,he⟩
  · exact le_of_eq (by ring)
  · intro y
    rw [hf]
    exact (h₀.axis y).2

theorem layer_budget (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K)
    {L : Lists (side C p)} {r : Recenter.Output (side C p)}
    (h : L.Valid C) (hr : Recenter.Verified C j p L r)
    {D : ℕ} (ht : (k+l+m)*side C p ≤ D*2^p) :
    Size (printLayers (C:=C) (p:=p) e v w j L) ((localFactor C j+98)*D*2^p) := by
  rw [mul_assoc]
  exact (layers_match e v w h hr).1.mono (Nat.mul_le_mul_left _ ht)

end UnitaryQFT.Preprocessing.Wired
