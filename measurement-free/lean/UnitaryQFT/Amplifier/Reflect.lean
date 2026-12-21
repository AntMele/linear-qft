import UnitaryQFT.Amplifier.Layer

/-! One comparison with zero implements either sign of the reflection. The temporary flags are separate from all registers being reflected. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open LinearQFT.Blocks
variable {n w v : ℕ}

def reflectList (n w : ℕ) (negate : Bool) :=
  above (w:=w) (v:=w+1) n (compareSign w true negate (fun _ => false))

noncomputable def reflectUnit (n w : ℕ) (negate : Bool) :=
  let R := flipZero (init (Word n) (0 : Word w))
  if negate then -R else R

theorem reflect_eq (n w : ℕ) (negate : Bool) :
    onRight (Word n) (diagonal (fun y : Word w => sign negate (decide (y = 0)))) =
    reflectUnit n w negate := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases hij : i = j <;> by_cases huv : u = v <;> by_cases hz : u = 0 <;>
    cases negate <;>
    simp_all [reflectUnit,onRight_apply,sign,flipZero,init,appendKet,
      Matrix.mul_apply,apply_ite (starRingEnd ℂ),mul_ite] <;> norm_num <;> exact Ne.symm huv

theorem pad_both (n w v : ℕ) :
    pad v ∘ both n w = line v ∘ packOut n w := by
  funext x
  exact pad_line (packOut n w x) _

theorem reflect_spec (n w : ℕ) (b : Bool) :
    let f := pad (w+1) ∘ both n w
    Acts (reflectList n w b) f f (reflectUnit n w b) 0 := by
  dsimp only [reflectList]
  rw [←reflect_eq,pad_both]
  exact above_spec n (sign_spec w b)

theorem reflect_size (n w : ℕ) (b : Bool) :
    (reflectList n w b).length ≤ 440*w+64 := by
  rw [reflectList,above,List.length_map]
  apply compareSize

end UnitaryQFT.Preprocessing.Amplifier
