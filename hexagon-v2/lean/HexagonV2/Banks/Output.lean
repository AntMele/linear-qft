import HexagonV2.Banks.Position

/-!
# Laying out the output bank

Undoing the final change of coordinates on a copy exposes the low
output word. A separate copy of the output exposes the frequencies.
Only the low word array of each copy is needed in the table.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def highSrc (q g : ℕ) : Pair q g ⊕ Pair q g → InPos q g ⊕ InPos q g
  | .inl s => Sum.inl (Sum.inr s)
  | .inr s => Sum.inr (Sum.inr s)

def highDst (u : ℕ) (h : q*(g+1) = m*2^D) : Pair q g ⊕ Pair q g → TablePos m D u
  | .inl s => Sum.inl (packet h s,seg 0 (offset D s))
  | .inr s => Sum.inl (packet h s,seg 1 (offset D s))

theorem highSrc_inj (q g : ℕ) : Function.Injective (highSrc q g) := by
  rintro (s|s) (t|t) e <;> simp [highSrc] at e ⊢ <;> exact e

theorem highDst_inj (u : ℕ) (h : q*(g+1) = m*2^D) :
    Function.Injective (highDst u h) := by
  rintro (s|s) (t|t) e <;> simp [highDst,packet_inj] at e ⊢ <;> exact e

theorem undo_output (hm : Moves (lastMap q g) a b) :
    Computes (lastMap q g).symm (width (In q g)*9+7*a) (9+7*b) := by
  obtain ⟨r,hr,he⟩ := hm.inverse
  refine Computes.direct ((duplicate (In q g)).seq (hr.right (In q g))) (by omega) ?_
  intro x
  rw [toggle_zero]
  have hi := he ((lastMap q g).symm x)
  rw [Equiv.apply_symm_apply] at hi
  exact Prod.ext rfl hi

theorem output_word (y : In q g) (i : Fin g) :
    (((lastMap q g).symm y).2 i).val = Correction.right i y := by
  rw [Correction.right, Overlap.low, Fin.cons_succ]
  rfl

theorem high_table (u : ℕ) (h : q*(g+1) = m*2^D) (hm : Moves (lastMap q g) a b) :
    ∃ f : In q g → Table m D u,
      Computes f (2*(width (In q g)*9)+7*a+10*width (Table m D u)) (27+7*b) ∧
      ∀ (y : In q g) (e : Pair q g ⊕ Pair q g),
        atBit (f y) (highDst u h e) =
          atBit ((lastMap q g).symm y,y) (highSrc q g e) := by
  obtain ⟨f,hf,he⟩ := matched (A:=In q g × In q g) (B:=Table m D u)
    _ _ (highSrc_inj q g) (highDst_inj u h)
  have hc := (undo_output hm).fork (Computes.copy (In q g))
  exact ⟨_, (hc.seq hf).mono (by omega) (by omega),fun y => he ((lastMap q g).symm y,y)⟩

end HexagonV2.Banks
