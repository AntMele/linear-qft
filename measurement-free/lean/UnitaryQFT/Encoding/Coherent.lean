import UnitaryQFT.Encoding.Lookup
import UnitaryQFT.Shifts.Uniform

/-! A physical average using a single local product circuit. The cost
of the signed selector is exhibited separately from this call. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Shifts

variable {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B] {m g a : ℕ}

omit [DecidableEq X] [Reg X] in
theorem mux_mul {I : Type} [Fintype I] [DecidableEq I] (U V : I → Sq X) :
    multiplex (fun i => U i * V i) = multiplex U * multiplex V := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases he : i = j <;> simp [multiplex,Matrix.mul_apply,Fintype.sum_prod_type,he,ite_mul,mul_ite]

omit [DecidableEq X] [Reg X] [Fintype X] in
theorem mux_const (I : Type) [DecidableEq I] (U : Sq X) :
    multiplex (fun _ : I => U) = onLeft U I := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [onLeft_apply]
  rfl

def selectorCost (m w : ℕ) := 2*tableCost w m + tableCost 3 m + 2*m

/-- Two table calls for writing and erasing the choice, one table
for signs and rejection, and one unconditional call of U. -/
theorem multiplex_slots {U : Sq ((X × Y) × B)} (hu : Gates 3 U g a)
    (p : Word m → Option (Bool × Y)) :
    Gates 3 (multiplex (fun i => slot U (p i)))
      (2*tableCost (width Y) m + tableCost 3 m + g) (max m a) := by
  have ha := word_table (fun i => route_gates (X := X) (B := B) (p i))
  have hb := word_table (fun i => (flag_gates (p i)).right ((X × Y) × B))
  simp only [slot,mux_mul,mux_const]
  exact ((ha.mul (hb.mul ((hu.left Bool).left (Word m)))).mul ha).mono (by omega) (by omega)

def signedCircuit (U : Sq ((X × Y) × B)) (p : Word m → Option (Bool × Y)) :=
  (onRight (Staged X Y B) (wordHadamards m))ᴴ *
    multiplex (fun i => slot U (p i)) * onRight (Staged X Y B) (wordHadamards m)

theorem signed_cost {U : Sq ((X × Y) × B)} (hu : Gates 3 U g a)
    (p : Word m → Option (Bool × Y)) :
    Gates 3 (signedCircuit U p) (selectorCost m (width Y) + g) (max m a) := by
  have h := (wordHadamards_gates m).right (Staged X Y B)
  exact ((h.adjoint.mul (multiplex_slots hu p)).mul h).mono
    (by unfold selectorCost; omega) (by omega)

omit [Reg B] in
theorem uniform_entry (B : Type) [Fintype B] [DecidableEq B] (m : ℕ) :
    onRight B (wordHadamards m) * init B (0 : Word m) = appendKet B (plus m) := by
  have e : init B (0 : Word m) = move (fun z : B => (z,0)) := by
    simpa [zeroIn,init] using (zero_move (A := B) (B := Word m))
  rw [e]
  ext ⟨y,i⟩ x
  rw [move_col,onRight_apply,appendKet,of_apply,← wordHadamards_apply,mul_basis]

def entrance (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [Reg Y] [DecidableEq Y] (z : B) (m : ℕ) :=
  init (Staged X Y B) (0 : Word m) * start X Y z

omit [Reg X] [Reg B] in
theorem signed_block {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun r => F r.2 r.1))
    (p : Word m → Option (Bool × Y)) :
    zeroBlock (entrance X Y z m) (signedCircuit U p) =
      ∑ i, ((2:ℂ)^m)⁻¹ • diagonal (lookup F (p i)) := by
  have he : zeroBlock (entrance X Y z m) (signedCircuit U p) =
      zeroBlock (appendWork (start X Y z) (plus m)) (multiplex (fun i => slot U (p i))) := by
    rw [zeroBlock,entrance,signedCircuit,zeroBlock,appendWork,← uniform_entry,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,coherent_average]
  simp only [slot_block hu,plus,norm_sc_sq,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_ofNat]

/-- Every expansion fitting the indicated number of fair bits is
realized exactly, including the sign and all rejection positions. -/
theorem realize {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B} {f : X → ℂ}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun r => F r.2 r.1))
    (hg : Gates 3 U g a) (h : Tickets F (2^m) (fun x => (2:ℂ)^m * f x)) :
    ∃ W, Gates 3 W (selectorCost m (width Y) + g) (max m a) ∧
      zeroBlock (entrance X Y z m) W = diagonal f := by
  obtain ⟨p,hp⟩ := h.pack (A := Word m) (card_word m).ge
  refine ⟨_,signed_cost hg p,?_⟩
  rw [signed_block hu]
  ext x y
  by_cases he : x = y
  · subst y
    simp only [Matrix.sum_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,← mul_sum,hp]
    field_simp
  · simp [Matrix.sum_apply,he]

end UnitaryQFT.Encoding
