import UnitaryQFT.Decoder.Size
import UnitaryQFT.Decoder.OrbitBits
import UnitaryQFT.Decoder.Offset
import UnitaryQFT.Decoder.Position

/-! The colored buckets are orbits under the additive groups
of low address bits. No two addresses reach the same position. -/
noncomputable section
namespace UnitaryQFT.Voting
open Decoder Polynomial
open scoped Classical
variable {t : ℕ} {α : Color → ColorField}

def moveBy (α : Color → ColorField) (c : Color) (i : Position t) (x : AddressBits t) :=
  act i (offset α c x)

theorem move_free (ha : Colors α) : Orbit.Free (moveBy (t:=t) α) where
  zero c i := by rw [moveBy,offset_zero,act_zero]
  add c i x y := by
    exact act_mul i (offset_const α c x) (offset_const α c y) (offset_const α c (x+y))
      (by rw [offset_add]; exact Address.product ha (offset_shape _ _ _) (offset_shape _ _ _))
  free c i x h := by
    apply offset_injective α c
    rw [offset_zero]
    exact act_free i (offset_const _ _ _) (offset_shape _ _ _).degree h

theorem separated_of_moves (ha : Colors α) (Q : Partitions (Position t))
    (h : ∀ u c i j, Q.Step u c i j → ∃ x : AddressBits t,
      (∀ l : Fin (8*t), 8*u ≤ l.val → x l = 0) ∧ moveBy α c i x = j) :
    ∃ mate, Q.Separated mate t := by
  apply separated_of_edges ha Q point point_zero
  intro u c i j _ hij
  obtain ⟨x,hx,rfl⟩ := h u c i j hij
  have hh : offset α c x ≠ 0 := by
    intro he
    exact hij.2 (by rw [moveBy,he,act_zero])
  have hs : Address α c (partner c) u (offset α c x) :=
    { offset_shape α c x with degree := offset_low α c x hx }
  let b : Move α := ⟨u,c,partner c,offset α c x,hs,hh⟩
  exact ⟨b,rfl,rfl,act_congr i (offset_const _ _ _)⟩

end UnitaryQFT.Voting
