import UnitaryQFT.Wired.Batch

/-! Group several temporary registers into a single word by an explicit ordering of their bits. This is only a relabeling of wires. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B D E : Type} [Reg A] [Reg B] [Reg D] [Reg E]
  {a b d n : ℕ}

def joinOrder (e : Pos A ≃ Fin a) (f : Pos B ≃ Fin b) : Pos (A × B) ≃ Fin (a+b) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv

def arrOrder {I : Type} [Fintype I] [DecidableEq I] (e : Fin a ≃ I)
    (f : Pos B ≃ Fin b) : Pos (I → B) ≃ Fin (a*b) :=
  (Equiv.prodCongr e.symm f).trans finProdFinEquiv

def packRight (e : Pos B ≃ Fin b) (c : Circuit (A × B)) : Circuit (A × Word b) :=
  view c (Equiv.sumCongr (Equiv.refl _) e)

theorem word_zeros (e : Pos A ≃ Fin a) : word e (zeros A) = 0 := by
  apply bit_ext
  intro i
  rw [at_word,word_read,at_zero,at_word,bit_zero]

theorem packRight_size {c : Circuit (A × B)} {g : ℕ} (h : Size c g) (e : Pos B ≃ Fin b) :
    Size (packRight e c) g := h.view _

theorem packRight_has {c : Circuit (A × B)} {U : Sq (A × B)}
    (h : Has c U) (e : Pos B ≃ Fin b) :
    let l := Equiv.prodCongr (Equiv.refl A) (word e).symm
    Has (packRight e c) (U.submatrix l l) := by
  apply h.view
  rintro ⟨x,y⟩ (i|i)
  · rfl
  · change atBit ((word e).symm y) i = bit y (e i).val
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using
      (word_read e ((word e).symm y) (e i)).symm

theorem pack_move [DecidableEq A] [DecidableEq B] {c : Circuit (A × B)}
    {F : A × B → A × B} (h : Has c (move F)) (e : Pos B ≃ Fin b) :
    let l := Equiv.prodCongr (Equiv.refl A) (word e).symm
    Has (packRight e c) (move fun z => l.symm (F (l z))) := by
  simpa only [move_view] using packRight_has h e

theorem unpack_zero (e : Pos A ≃ Fin a) : (word e).symm (zeros (Word a)) = zeros A := by
  rw [zeros_word,←word_zeros e,Equiv.symm_apply_apply]

def spreadOrder (a b : ℕ) : Pos (Word a × Word b) ≃ Fin (a+b) := finSumFinEquiv

end UnitaryQFT.Preprocessing.Wired
