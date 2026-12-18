import LinearQFT.Circuit.Network

/-! The addends in Figure 2 can be read from individual data bits.
In particular, extracting the high block involves no scan of the suffix. -/

noncomputable section
namespace LinearQFT.Circuit
open Inject Resource Matrix
variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {a p b q P : ℕ}

structure Addends (f g : A → Word p) : Prop where
  projF : Projection f
  projG : Projection g
  zeroF : f (zeros A) = 0
  zeroG : g (zeros A) = 0

theorem block_addends (p a : ℕ) : Addends (firstAddend p a) (secondAddend p a) where
  projF := (Projection.scaledWord a p a).comp Projection.fst
  projG := (Projection.widen a p).comp Projection.snd
  zeroF := by simp [firstAddend, scaled]
  zeroG := by simp [secondAddend]

theorem top_proj (b q : ℕ) : Projection (Blocks.top (q := q) b) := by
  intro i
  change Fin (min b q) at i
  refine .inr ⟨(⟨i.val + (q-b), by omega⟩ : Fin q), ?_⟩
  intro x
  simp [bit, Blocks.top_val, Nat.testBit_div_two_pow]

theorem adjacent_addends (b q : ℕ) : Addends (leftInput b q) (rightInput b q) where
  projF := (Projection.scaledWord b (2*b) (b + min b q)).comp Projection.fst
  projG := (Projection.widen (min b q) (2*b)).comp ((top_proj b q).comp Projection.snd)
  zeroF := by simp [leftInput, scaled]
  zeroG := by simp [rightInput, Blocks.top_val]

variable {f g : A → Word p}

theorem first_cost (hp : 3 ≤ P) (h : Projection f) :
    Gates P (perm (addR f)) (45*p+1) (p+1) := by
  apply (((projected_add hp h).left _).view (Wiring.assoc _ _ _).symm).permute
  rintro ⟨x,y,z⟩
  simp [addR,addInto]

theorem second_cost (hp : 3 ≤ P) (h : Projection g) :
    Gates P (perm (addS g)) (45*p+1) (p+1) := by
  have he := ((Wiring.refl A).prod (Wiring.comm (Word p) (Word p))).trans
    (Wiring.assoc _ _ _).symm
  apply (((projected_add hp h).left _).view he).permute
  rintro ⟨x,y,z⟩
  simp [addS,addInto]

theorem interaction_cost (hp : 3 ≤ P) (h : Addends f g) :
    Gates P (Inject.interact f g) (90*p+2) (p+1) :=
  ((second_cost hp h.projG).mul (first_cost hp h.projF)).mono (by omega) (by omega)

theorem correction_cost (hp : p ≤ P) (h : Addends f g) (o : Pair p) :
    Gates P (diagonal (correction f g o)) (2*p) 0 :=
  ((projected_phase h.projF h.zeroF o.2 hp).mul
    (projected_phase h.projG h.zeroG o.1 hp)).gate.mono (by omega) le_rfl

end LinearQFT.Circuit
