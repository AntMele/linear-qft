import UnitaryQFT.Quantum.Implementation
import LinearQFT.Circuit.Adder
import LinearQFT.Circuit.Parallel

/-!
Physical shift registers for Section IV. The two adders act on a single data
register, sharing one clean carry qubit. Both shifts and the core workspace
remain accessible. In particular, there is only one application of the core,
independent of how many shift values are in superposition.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix

/-- Order of the registers is data, core workspace, input shift, output shift. -/
abbrev Space (P : ℕ) (B : Type) := (Word P × B) × Shift P

def translate {P : ℕ} (B : Type) (f : Shift P → Word P) : Equiv.Perm (Space P B) where
  toFun z := ((z.1.1 + f z.2, z.1.2), z.2)
  invFun z := ((z.1.1 - f z.2, z.1.2), z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Wire the data and the output shift to the phase circuit. -/
def inputView (P : ℕ) (B : Type) : Space P B ≃ Shift P × (B × Word P) where
  toFun z := ((z.1.1, z.2.2), z.1.2, z.2.1)
  invFun z := ((z.1.1, z.2.1), z.2.2, z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Wire the input shift and the data to the inverse phase circuit. -/
def outputView (P : ℕ) (B : Type) : Space P B ≃ Shift P × (B × Word P) where
  toFun z := ((z.2.1, z.1.1), z.1.2, z.2.2)
  invFun z := ((z.1.2, z.2.1), z.1.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem inputView_wire (P : ℕ) (B : Type) [Reg B] : Wiring (inputView P B) := by
  rintro ((i|i)|(i|i))
  · exact ⟨Sum.inl (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), fun _ => rfl⟩

theorem outputView_wire (P : ℕ) (B : Type) [Reg B] : Wiring (outputView P B) := by
  rintro ((i|i)|(i|i))
  · exact ⟨Sum.inr (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩

variable {P g a d b : ℕ} {B : Type}

def inputShift (P : ℕ) (B : Type) [DecidableEq B] : Sq (Space P B) :=
  perm (translate B Prod.fst)

def outputShift (P : ℕ) (B : Type) [DecidableEq B] : Sq (Space P B) :=
  perm (translate B Prod.snd)

theorem inputShift_gates (P : ℕ) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Gates 3 (inputShift P B) (42 * P + 1) 1 :=
  (((add_cost (P := 3) le_rfl P).left (B × Word P)).view (outputView_wire P B)).permute
    (fun _ => rfl)

theorem outputShift_gates (P : ℕ) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Gates 3 (outputShift P B) (42 * P + 1) 1 :=
  ((((add_cost (P := 3) le_rfl P).view (Wiring.comm _ _)).left (B × Word P)).view
    (inputView_wire P B)).permute (fun _ => rfl)

def phasePair (Φ : Angle P) : Sq (Shift P) :=
  diagonal (fun z => turn (Φ z.1 z.2))

def inputPhase (Φ : Angle P) (B : Type) [DecidableEq B] : Sq (Space P B) :=
  diagonal (fun z => turn (Φ z.1.1 z.2.2))

def outputPhase (Φ : Angle P) (B : Type) [DecidableEq B] : Sq (Space P B) :=
  diagonal (fun z => turn (-Φ z.2.1 z.1.1))

theorem inputPhase_eq (Φ : Angle P) (B : Type) [DecidableEq B] :
    inputPhase Φ B = (onLeft (phasePair Φ) (B × Word P)).submatrix
      (inputView P B) (inputView P B) := by
  ext ⟨⟨x,b⟩,a,t⟩ ⟨⟨y,c⟩,u,v⟩
  change _ = onLeft (phasePair Φ) (B × Word P) ((x,t), b,a) ((y,v), c,u)
  simp only [onLeft_apply, phasePair, inputPhase, diagonal_apply, Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

theorem outputPhase_eq (Φ : Angle P) (B : Type) [DecidableEq B] :
    outputPhase Φ B = (onLeft (phasePair Φ)ᴴ (B × Word P)).submatrix
      (outputView P B) (outputView P B) := by
  ext ⟨⟨x,b⟩,a,t⟩ ⟨⟨y,c⟩,u,v⟩
  change _ = onLeft (phasePair Φ)ᴴ (B × Word P) ((a,x), b,t) ((u,y), c,v)
  rw [onLeft_apply, phasePair, diagonal_conjTranspose]
  simp only [outputPhase, diagonal_apply, Prod.mk.injEq, Pi.star_apply]
  split_ifs <;> first | rfl | tauto | rw [turn, mul_neg, phase_neg]; rfl

def shifted (U : Sq (Word P × B)) (i : Shift P) : Sq (Word P × B) :=
  U.submatrix ((Equiv.subRight i.2).prodCongr (Equiv.refl B))
    ((Equiv.addRight i.1).prodCongr (Equiv.refl B))

variable [Fintype B] [DecidableEq B]

/-- With no diagonal gates, the matrix element is read at the two shifted indices. -/
theorem shifted_eq (U : Sq (Word P × B)) :
    multiplex (shifted U) = outputShift P B * (onLeft U (Shift P) * inputShift P B) := by
  ext ⟨⟨y,c⟩,j⟩ ⟨⟨x,w⟩,i⟩
  rw [outputShift, perm_mul, inputShift, ← move_perm, move_col]
  change _ = onLeft U (Shift P) ((y-j.2,c),j) ((x+i.1,w),i)
  rw [onLeft_apply, multiplex, of_apply]
  by_cases h : j = i
  · subst j; rw [if_pos rfl, if_pos rfl]; rfl
  · rw [if_neg h, if_neg h]

/-- Cost of the two translations, unconditional apart from the supplied core. -/
theorem shifted_gates [Reg B] {U : Sq (Word P × B)} (hu : Gates 3 U g a) :
    Gates 3 (multiplex (shifted U)) (g + 84*P + 2) (max a 1) := by
  rw [shifted_eq]
  exact ((outputShift_gates P B).mul ((hu.left (Shift P)).mul
    (inputShift_gates P B))).mono (by omega) (by omega)

/-- Both local phases are evaluated before the corresponding modular addition. -/
theorem sandwich_eq (Φ : Angle P) (U : Sq (Word P × B)) :
    multiplex (Taylor.sandwich Φ U) =
      outputShift P B * (outputPhase Φ B * (onLeft U (Shift P) * inputShift P B) *
        inputPhase Φ B) := by
  ext ⟨⟨y,c⟩,j⟩ ⟨⟨x,w⟩,i⟩
  rw [outputShift, perm_mul, inputPhase, mul_diagonal, outputPhase, diagonal_mul,
    inputShift, ← move_perm, move_col]
  change _ = turn (-Φ j.1 (y-j.2)) * onLeft U (Shift P) ((y-j.2,c),j) ((x+i.1,w),i) *
    turn (Φ x i.2)
  rw [onLeft_apply, multiplex, of_apply]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, if_pos rfl, Taylor.sandwich, mul_diagonal, diagonal_mul]
    rfl
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

theorem inputPhase_gates [Reg B] {Φ : Angle P} (hφ : Gates 3 (phasePair Φ) d b) :
    Gates 3 (inputPhase Φ B) d b := by
  rw [inputPhase_eq]
  exact (hφ.left _).view (inputView_wire _ _)

theorem outputPhase_gates [Reg B] {Φ : Angle P} (hφ : Gates 3 (phasePair Φ) d b) :
    Gates 3 (outputPhase Φ B) d b := by
  rw [outputPhase_eq]
  exact (hφ.adjoint.left _).view (outputView_wire _ _)

/-- The scratch cost is a maximum since each primitive returns its scratch clean. -/
theorem sandwich_gates [Reg B] {Φ : Angle P} {U : Sq (Word P × B)}
    (hu : Gates 3 U g a) (hφ : Gates 3 (phasePair Φ) d b) :
    Gates 3 (multiplex (Taylor.sandwich Φ U)) (g + 2*d + 84*P + 2) (max a (max b 1)) := by
  rw [sandwich_eq]
  have hc := (hu.left (Shift P)).mul (inputShift_gates P B)
  have he := ((outputPhase_gates hφ).mul hc).mul (inputPhase_gates hφ)
  exact ((outputShift_gates P B).mul he).mono (by omega) (by omega)

/-- Dropping the diagonals gives exactly the translated core. -/
theorem sandwich_zero (U : Sq (Word P × B)) :
    Taylor.sandwich (fun _ _ => 0) U = shifted U := by
  funext i
  ext y x
  rw [Taylor.sandwich, mul_diagonal, diagonal_mul]
  simp [shifted]

theorem sandwich_zero_gates [Reg B] {U : Sq (Word P × B)} (hu : Gates 3 U g a) :
    Gates 3 (multiplex (Taylor.sandwich (fun _ _ => 0) U)) (g + 84*P + 2) (max a 1) := by
  rw [sandwich_zero]
  exact shifted_gates hu

end UnitaryQFT.Shifts
