import LinearQFT.Quantum.Channel

/-! Composition, reference systems and the special case without a reference. -/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C R : Type}

def slice (X : Sq (A × R)) (r s : R) : Sq A := of fun i j => X (i,r) (j,s)

section
variable [Fintype A]

theorem trace_unit (X Y : Sq (A × Unit)) :
    (X * Y).trace = (slice X () () * slice Y () ()).trace := by
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, slice]

theorem op_unit {X : Sq (A × Unit)} (h : OpLE X 1) :
    OpLE (slice X () ()) 1 := by
  intro x
  have H := h (fun i => x i.1)
  have he (y : Ket (A × Unit)) : len y = len (fun i => y (i,())) := by
    apply len_eq_of_sq
    simp [len_sq_fibers]
  rw [he, he (fun i => x i.1)] at H
  simpa [slice, mulVec, dotProduct, Fintype.sum_prod_type] using H

omit [Fintype A] in
@[simp] theorem slice_unit (X : Sq A) : slice (onLeft X Unit) () () = X := by
  ext i j
  simp [slice, onLeft_apply]

theorem TraceLE.unit {X : Sq A} {d : ℝ} (h : TraceLE X d) :
    TraceLE (onLeft X Unit) d := by
  intro M hm
  rw [trace_unit, slice_unit]
  exact h _ (op_unit hm)

namespace Process
theorem act_slice (F : Process A B) [Fintype R] [DecidableEq R]
    (X : Sq (A × R)) (r s : R) :
    slice ((F.withRef R).act X) r s = F.act (slice X r s) := by
  ext i j
  simp [slice, act, withRef, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, onLeft_apply, ite_mul, apply_ite (starRingEnd ℂ), mul_ite, conjTranspose_apply]

theorem ext_ref {F G : Process A B} (h : ∀ X, F.act X = G.act X)
    [Fintype R] [DecidableEq R] (X : Sq (A × R)) :
    (F.withRef R).act X = (G.withRef R).act X := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change slice ((F.withRef R).act X) r s i j = slice ((G.withRef R).act X) r s i j
  rw [act_slice, act_slice, h]

variable [Fintype B] {F G : Process A B} {d e : ℝ}

theorem DiamondLE.noRef (h : DiamondLE F G d) {X : Sq A} (hx : TraceLE X 1) :
    TraceLE (F.act X - G.act X) d := by
  intro M hm
  have H := h Unit _ hx.unit _ (hm.onLeft zero_le_one Unit)
  rw [Matrix.mul_sub, trace_sub, trace_unit, trace_unit, slice_unit, act_slice,
    act_slice, slice_unit] at H
  rw [Matrix.mul_sub, trace_sub]
  exact H

theorem DiamondLE.refl (F : Process A B) : DiamondLE F F 0 := by
  intro R _ _ X _
  rw [sub_self]
  exact TraceLE.zero

theorem DiamondLE.of_eq (h : ∀ X, F.act X = G.act X) : DiamondLE F G 0 := by
  intro R _ _ X _
  rw [ext_ref h, sub_self]
  exact TraceLE.zero

theorem TP.seq [Fintype C] {H : Process B C} (h : F.TP) (k : H.TP) :
    (F.seq H).TP := h.bind (fun _ => k)

omit [Fintype A] in
theorem seq_ref (F : Process A B) (H : Process B C) (R : Type) [Fintype R]
    [DecidableEq R] :
    (F.seq H).withRef R = (F.withRef R).seq (H.withRef R) := bind_ref _ _ _

theorem DiamondLE.seq [Fintype C] {H J : Process B C} (h : DiamondLE F G d)
    (k : DiamondLE H J e) (hf : F.TP) (hj : J.TP) :
    DiamondLE (F.seq H) (G.seq J) (d+e) := by
  intro R _ _ X hx
  rw [seq_ref, seq_ref, seq_act, seq_act, add_comm]
  apply (k R _ ((hf.withRef R).contract hx)).triangle
  rw [← act_sub]
  exact (hj.withRef R).contract (h R _ hx)

end Process
end
end LinearQFT
