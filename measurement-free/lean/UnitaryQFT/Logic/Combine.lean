import UnitaryQFT.Logic.Routing

/-! Compute each intermediate value once. All scratch space is accounted for, including intermediate values that can be discarded after uncomputation. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Plan
set_option synthInstance.maxSize 2048

variable {A B D : Type} [Reg A] [Reg B] [Reg D] {b g h : ℕ}

def pair (p : Plan A B) (q : Plan A D) : Plan A (B × D) :=
  pack (spreadOrder p.extra q.extra)
    (seq (view (left p.code (D × Word q.extra)) pairFirstW)
      (view (left q.code (B × Word p.extra)) pairNextW))

def chain (e : Pos B ≃ Fin b) (p : Plan A B) (q : Plan B D) : Plan A D :=
  pack (joinOrder (joinOrder e (wordOrder p.extra)) (wordOrder q.extra))
    (seq (view (left p.code (D × Word q.extra)) chainFirstW)
      (view (left q.code (A × Word p.extra)) chainNextW))

variable {p : Plan A B} {q : Plan A D} {t : Plan B D}

theorem Cost.pair (hp : p.Cost g) (hq : q.Cost h) : (p.pair q).Cost (g+h) := by
  apply pack_cost _ _ (Nat.add_le_add hp.space hq.space)
  exact ((hp.gates.left _).view _).seq ((hq.gates.left _).view _)

theorem Cost.chain (hp : p.Cost g) (ht : t.Cost h) (e : Pos B ≃ Fin b) :
    (p.chain e t).Cost (b+g+h) := by
  apply pack_cost _ _ (Nat.add_le_add (Nat.add_le_add_left hp.space b) ht.space)
  exact (((hp.gates.left _).view _).seq ((ht.gates.left _).view _)).mono (by omega)

variable [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] {f : A → B} {u : A → D} {v : B → D}

theorem Computes.pair (hp : p.Computes f) (hq : q.Computes u) :
    (p.pair q).Computes (fun x => (f x,u x)) := by
  obtain ⟨F,hF,h⟩ := hp
  obtain ⟨U,hU,k⟩ := hq
  have h₁ := (hF.leftMove (D × Word q.extra)).viewMove pairFirst pairFirstW pairFirst_read
  have h₂ := (hU.leftMove (B × Word p.extra)).viewMove pairNext pairNextW pairNext_read
  refine pack_has (h₁.thenMove h₂) _ ?_
  intro x
  simp only [pairFirst,pairNext,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,zeros_prod,h,k]

theorem Computes.chain (hp : p.Computes f) (ht : t.Computes v) (e : Pos B ≃ Fin b) :
    (p.chain e t).Computes (fun x => v (f x)) := by
  obtain ⟨F,hF,h⟩ := hp
  obtain ⟨V,hV,k⟩ := ht
  have h₁ := (hF.leftMove (D × Word t.extra)).viewMove chainFirst chainFirstW chainFirst_read
  have h₂ := (hV.leftMove (A × Word p.extra)).viewMove chainNext chainNextW chainNext_read
  refine pack_has (h₁.thenMove h₂) _ ?_
  intro x
  simp only [chainFirst,chainNext,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,zeros_prod,h,k]

end Plan

end UnitaryQFT.Preprocessing.Wired
