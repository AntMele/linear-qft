import UnitaryQFT.Wired.CarryBit

/-! Split off the two low bits and the carry. The higher words reuse the first of these bits for the next carry. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Resource
open LinearQFT.Assembly (bit_low bit_high_join)
namespace Ripple

def joinBit (p : ℕ) : Fin p ⊕ Unit ≃ Fin (p+1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (.inr ()) Sum.inl
  left_inv := by rintro (i|⟨⟩) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

def gatherW (s : ℕ) : Pos (Pair s × Three) ≃ Pos (Pair (s+1) × Bool) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr ((Equiv.sumSumSumComm _ _ _ _).trans
      (Equiv.sumCongr (joinBit s) (joinBit s))) (Equiv.refl _))

def zoomW (s : ℕ) : Pos ((Pair s × Bool) × (Bool × Bool)) ≃ Pos (Pair s × Three) :=
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _).symm)

theorem top {s : ℕ} (a : Word s) (b : Bool) (i : Fin s) :
    bit (LinearQFT.Circuit.pack s (a,b)) (i.val+1) = bit a i.val := by
  change bit (joinWord a (oneBit.symm b)) (i.val+1) = _
  rw [bit_high_join _ _ (by omega)]
  rfl

theorem bottom {s : ℕ} (a : Word s) (b : Bool) : bit (LinearQFT.Circuit.pack s (a,b)) 0 = b := by
  change bit (joinWord a (oneBit.symm b)) 0 = _
  rw [bit_low _ _ (by decide)]
  exact oneBit.apply_symm_apply b

theorem gather_bit (s : ℕ) (u : Pair (s+1) × Bool) (i : Pos (Pair s × Three)) :
    atBit ((Adder.gather s).symm u) i = atBit u (gatherW s i) := by
  obtain ⟨⟨⟨a,b⟩,⟨⟨c,d⟩,e⟩⟩,rfl⟩ := (Adder.gather s).surjective u
  rw [Equiv.symm_apply_apply]
  rcases i with ((i|i)|((⟨⟩|⟨⟩)|⟨⟩))
  · exact (top a c i).symm
  · exact (top b d i).symm
  · exact (bottom a c).symm
  · exact (bottom b d).symm
  · rfl

theorem zoom_bit (s : ℕ) (u : Pair s × Three)
    (i : Pos ((Pair s × Bool) × (Bool × Bool))) :
    atBit (Adder.zoom s u) i = atBit u (zoomW s i) := by
  rcases i with ((i|i)|(i|i)) <;> rfl

def expand (s : ℕ) (c : Circuit (Pair s × Bool)) : Circuit (Pair (s+1) × Bool) :=
  view (seq (seq (right up (Pair s)) (view (left c (Bool × Bool)) (zoomW s)))
    (right down (Pair s))) (gatherW s)

theorem expand_has {s : ℕ} {c : Circuit (Pair s × Bool)} (hc : Has c (move carryAdd)) :
    Has (expand s c) (move carryAdd) := by
  have hm := (hc.leftMove (Bool × Bool)).viewMove (Adder.zoom s) (zoomW s) (zoom_bit s)
  have he := ((up_has.rightMove (Pair s)).thenMove hm).thenMove (down_has.rightMove (Pair s))
  refine (he.viewMove (Adder.gather s).symm (gatherW s) (gather_bit s)).changeMove ?_
  intro u
  change Adder.gather s (Adder.step ((Adder.gather s).symm u)) = carryAdd u
  rw [Adder.step_correct,Equiv.apply_symm_apply]

end Ripple

end UnitaryQFT.Preprocessing.Wired
