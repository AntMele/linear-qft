import UnitaryQFT.Omitted.Input
import UnitaryQFT.Retain.Generate
import UnitaryQFT.Tiles.Finish

/-! The middle circuit preserves the value of the random index in the target matrix. Undoing the Hadamards therefore extracts the average, even if the physical circuit is only approximately diagonal in this index. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

noncomputable def expectation (V : B → Sq A) : Sq A :=
  Matrix.of fun y x => avg (fun i => V i y x)

omit [Reg A] in
theorem sandwich_entry (V : Word b → Sq A) (y x : A) :
    ((onRight A (plusGate b))ᴴ * (multiplex V * onRight A (plusGate b))) (y,0) (x,0) =
      avg (fun i => V i y x) := by
  have hs : star (sc b) = sc b := by simp [sc]
  rw [avg_words]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,onRight_apply,mix_entry,
    apply_ite (star : ℂ → ℂ),hs,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    multiplex,Matrix.of_apply]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.sum_ite_eq,mem_univ,if_true,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv,← sc_mul]
  ring

theorem mean_close {t : Circuit (A × Word b)} {V : Word b → Sq A}
    (ht : Close t (multiplex V) δ) : Close (mean b t) (expectation V) δ := by
  have hh := (mix_has b).right A
  have he := (Banks.finish_exact ((Layer.exact hh).seq ht (contract hh)) hh.adj).hide
    (b:=b) (Equiv.refl _)
  rw [zero_add] at he
  convert he using 1
  ext y x
  rw [read_block,zeros_word]
  exact (sandwich_entry V y x).symm

theorem average_close {V : B → Sq A} (hc : Close c (multiplex V) δ) (e : Pos B ≃ Fin b) :
    Close (Payloads.averageOver e c) (expectation V) δ := by
  let f := (word e).symm
  let l := Equiv.prodCongr (Equiv.refl A) f
  have he : Close (packRight e c) ((multiplex V).submatrix l l) δ := by
    apply hc.view
    rintro ⟨x,y⟩ (i|i)
    · rfl
    · change atBit ((word e).symm y) i = bit y (e i).val
      simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using
        (word_read e ((word e).symm y) (e i)).symm
  have hv : (multiplex V).submatrix l l = multiplex (V ∘ f) := by
    ext x y
    simp [multiplex,l,f.injective.eq_iff]
  rw [hv] at he
  convert mean_close he using 1
  ext x y
  exact (avg_equiv f _ _ (fun _ => rfl)).symm

end Sandwich

end UnitaryQFT.Preprocessing.Wired
