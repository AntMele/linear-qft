import HexagonV2.Routed.Semantics
import HexagonV2.Transport.Batch
import HexagonV2.Physical.Control

/-!
# Physical cost of extracting headers and record contents

The empty field has no wires. The header pass therefore changes only
the layout of the batch input and output. A disjoint selection copies
the requested payload wires in one additional layer.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def emptyInput (m p : ℕ) (Q : Type) :
    (Degrees m p × Q) ≃ ((Degrees m p × (Fin m → Unit)) × Q) where
  toFun z := ((z.1,fun _ => ()),z.2)
  invFun z := (z.1.1,z.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem empty_layout (m p : ℕ) (Q : Type) [Reg Q] : Wiring (emptyInput m p Q) := by
  rintro ((j|⟨i,t⟩)|j)
  · exact ⟨Sum.inl j,fun _ => rfl⟩
  · exact nomatch t
  · exact ⟨Sum.inr j,fun _ => rfl⟩

private def reorder (p : ℕ) : (Bool × Word p × Bucket p Unit) ≃ Meta p where
  toFun := asMeta
  invFun z := (z.1,z.2.2.2.2,(z.2.2.1,z.2.2.2.1),z.2.1,())
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reorder_layout (p : ℕ) : Wiring (reorder p) := by
  rintro (a|b|c|d|e)
  · exact ⟨Sum.inl a,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl b))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl (Sum.inl c))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl (Sum.inr d))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl e),fun _ => rfl⟩

theorem heads_cost (c : ℕ) : ∃ C, HeadsCost c C := by
  obtain ⟨C,hC⟩ := batch_cost c
  refine ⟨C,?_⟩
  intro m n p k h R hm hk hh
  have hw := (split_layout (Fin n) Bool (Word p × Bucket p Unit)).symm.trans
    (each_layout (reorder_layout p) (Fin n))
  have hs := ((hC R hm hk hh Unit).input (empty_layout m p R.Coins)).output
    (hw.prod (Wiring.refl (Bool × R.Coins)))
  simp only [width_unit,zero_add,Nat.clog_zero_right,add_zero] at hs
  exact hs

private theorem payload_pick (n p : ℕ) (Q A : Type) [Reg Q] [Reg A] :
    Pick (fun z : Replicate.Data n p (Bucket p A) × Bool × Q =>
      fun i => (z.1.2 i).2.2.2) := by
  let e (v : Fin n × Pos A) :=
    (Sum.inl (Sum.inl (Sum.inr (v.1,Sum.inr (Sum.inr (Sum.inr v.2))))) :
      Pos (Replicate.Data n p (Bucket p A) × Bool × Q) ⊕ Pos (Fin n → A))
  refine ⟨⟨e,?_⟩,fun _ _ => rfl⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have ht := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he)))
  exact Prod.ext ht.1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ht.2)))

theorem payload_cost (c : ℕ) : ∃ C, PayloadCost c C := by
  obtain ⟨C,hC⟩ := batch_cost c
  refine ⟨11*C+9,?_⟩
  intro m n p k h R hm hk hh A _ _ _
  have hb := hC R hm hk hh A
  have hw : width (Fin n → A) ≤ C*2^k*(width A+p+1) := by
    apply le_trans _ hb.width_le
    simp only [Replicate.Data,Replicate.Rows,width_prod,width_array,Bucket]
    exact le_trans (Nat.mul_le_mul_left _ (by omega))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hs := hb.seq (payload_pick n p R.Coins A).compute
  exact hs.mono (by ring_nf at hw ⊢; omega) (by ring_nf; omega)

end HexagonV2.Ports
