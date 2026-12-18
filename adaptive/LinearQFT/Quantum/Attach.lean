import LinearQFT.Quantum.Mixing

/-! Initializing a new register in a fixed state independently of the input.
This construction works for arbitrary complex matrices on the other register. -/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C I : Type}

def tensor (X : Sq A) (Y : Sq B) : Sq (A × B) := Matrix.kronecker X Y

theorem tensor_entry (X : Sq A) (Y : Sq B) (i j : A) (r s : B) :
    tensor X Y (i,r) (j,s) = X i j * Y r s := rfl

theorem pair_state (x : Ket A) (y : Ket B) :
    tensor (pureState x) (pureState y) = pureState (pairKet x y) :=
  (pure_pair _ _).symm

theorem average_tensor [Fintype I] (P : Law I) (f : I → Sq A) (Y : Sq B) :
    tensor (average P f) Y = average P (fun i => tensor (f i) Y) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [tensor_entry, avg_entry, sum_mul, mul_assoc]

theorem tensor_average [Fintype I] (P : Law I) (f : I → Sq B) (X : Sq A) :
    tensor X (average P f) = average P (fun i => tensor X (f i)) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [tensor_entry, avg_entry, mul_sum, mul_left_comm (X i j)]

theorem slice_tensor (X : Sq A) (Y : Sq B) (r s : B) :
    slice (tensor X Y) r s = Y r s • X := by
  ext i j
  exact mul_comm _ _

theorem Process.act_tensor [Fintype A] [Fintype C] [DecidableEq C] (F : Process A B)
    (X : Sq A) (Y : Sq C) : (F.withRef C).act (tensor X Y) = tensor (F.act X) Y := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change slice ((F.withRef C).act (tensor X Y)) r s i j = slice (tensor (F.act X) Y) r s i j
  rw [act_slice, slice_tensor, act_smul, slice_tensor]

def prependKet (B : Type) [DecidableEq B] (x : Ket A) : Op B (A × B) :=
  of fun y i => if y.2 = i then x y.1 else 0

section
variable [Fintype B] [DecidableEq B]

theorem prepend_product (x : Ket A) (y : Ket B) :
    prependKet B x *ᵥ y = pairKet x y := by
  funext ⟨i,j⟩
  simp [mulVec, dotProduct, prependKet, ite_mul, pairKet]

theorem prepend_act (x : Ket A) (Y : Sq B) :
    prependKet B x * Y * (prependKet B x)ᴴ = tensor (pureState x) Y := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [Matrix.mul_apply, prependKet, ite_mul, mul_ite, conjTranspose_apply,
    apply_ite (starRingEnd ℂ), tensor_entry, pureState, vecMulVec_apply]
  ring

variable [Fintype A]

theorem prepend_iso {x : Ket A} (h : len x = 1) : IsIso (prependKet B x) := by
  intro y
  rw [prepend_product, pair_len, h, one_mul]

theorem TraceLE.tensor_pure_left {Y : Sq B} {d : ℝ} (h : TraceLE Y d)
    {x : Ket A} (hx : len x = 1) : TraceLE (tensor (pureState x) Y) d := by
  rw [← prepend_act, ← Process.single_act]
  exact (Process.TP.single (prepend_iso hx)).contract h

end

theorem append_act [Fintype A] [DecidableEq A] (y : Ket B) (X : Sq A) :
    appendKet A y * X * (appendKet A y)ᴴ = tensor X (pureState y) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [Matrix.mul_apply, appendKet, ite_mul, mul_ite, conjTranspose_apply,
    apply_ite (starRingEnd ℂ), tensor_entry, pureState, vecMulVec_apply]
  ring

theorem TraceLE.tensor_pure_right [Fintype A] [Fintype B] [DecidableEq A] {X : Sq A}
    {d : ℝ} (h : TraceLE X d) {y : Ket B} (hy : len y = 1) :
    TraceLE (tensor X (pureState y)) d := by
  rw [← append_act, ← Process.single_act]
  exact (Process.TP.single (append_iso hy)).contract h

end LinearQFT
