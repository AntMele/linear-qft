import LinearQFT.Circuit.Layout
import LinearQFT.Fourier.Measurement
import LinearQFT.Quantum.Gram

/-!
Cost certificates for the coherent parts of a circuit. The parameter P
bounds the denominator exponent of all dyadic phase angles. The final two
indices bound the number of elementary operations and the maximum extra
workspace, respectively. All extra qubits start and end at zero.
-/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Resource

def flipBit : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

def cx : Bool × Bool ≃ Bool × Bool where
  toFun x := (x.1, x.2 ^^ x.1)
  invFun x := (x.1, x.2 ^^ x.1)
  left_inv x := by simp
  right_inv x := by simp

def rotation {p : ℕ} (t : Word p) : Sq Bool := diagonal (fun x => if x then χ t else 1)

def zeroIn (A B : Type) [DecidableEq A] [Reg B] [DecidableEq B] :=
  appendKet A (basis (zeros B))

inductive Gates (P : ℕ) : {A : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    Sq A → ℕ → ℕ → Prop
  | skip {A : Type} [Reg A] [Fintype A] [DecidableEq A] : Gates P (1 : Sq A) 0 0
  | H : Gates P hadamard 1 0
  | X : Gates P (perm flipBit) 1 0
  | phase {p : ℕ} (t : Word p) (h : p ≤ P) : Gates P (rotation t) 1 0
  | cnot : Gates P (perm cx) 1 0
  | mul {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U V : Sq A} {g k a b : ℕ}
      (hv : Gates P V k b) (hu : Gates P U g a) : Gates P (V * U) (k+g) (max b a)
  | left {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g a : ℕ}
      (hu : Gates P U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
      Gates P (onLeft U B) g a
  | view {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {g a : ℕ} (hu : Gates P U g a) {e : B ≃ A} (he : Wiring e) :
      Gates P (U.submatrix e e) g a
  | clean {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {V : Sq (A × B)} {g a : ℕ} (hv : Gates P V g a)
      (restored : V * zeroIn A B = zeroIn A B * U) :
      Gates P U (g + width B) (a + width B)
  | mono {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g a k b : ℕ}
      (hu : Gates P U g a) (hg : g ≤ k) (ha : a ≤ b) : Gates P U k b

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
variable {P g a : ℕ} {U : Sq A}

omit [Reg A] in
theorem zeroIn_iso : IsIso (zeroIn A B) := append_iso (len_basis _)

omit [Reg A] in
theorem restored_iso {V : Sq (A × B)} (hv : IsIso V)
    (h : V * zeroIn A B = zeroIn A B * U) : IsIso U := by
  intro x
  rw [← zeroIn_iso (B := B) (U *ᵥ x), mulVec_mulVec, ← h, ← mulVec_mulVec, hv, zeroIn_iso]

theorem Gates.iso (h : Gates P U g a) : IsIso U := by
  induction h with
  | skip => exact iso_one
  | H => exact hadamard_iso
  | X => exact perm_iso _
  | phase t _ => exact diagonal_iso (fun i => by cases i <;> simp)
  | cnot => exact perm_iso _
  | mul _ _ ih ih' => exact ih.mul ih'
  | left _ _ ih => exact ih.onLeft _
  | view _ _ ih => exact ih.coords _ _
  | clean _ he ih => exact restored_iso ih he
  | mono _ _ _ ih => exact ih

theorem Gates.right (h : Gates P U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Gates P (onRight B U) g a :=
  (h.left B).view (Wiring.comm _ _)

theorem Gates.precision {J : ℕ} (h : Gates P U g a) (hp : P ≤ J) :
    Gates J U g a := by
  induction h with
  | skip => exact .skip
  | H => exact .H
  | X => exact .X
  | phase t ht => exact .phase _ (ht.trans hp)
  | cnot => exact .cnot
  | mul _ _ ih ih' => exact ih.mul ih'
  | left _ _ ih => exact ih.left _
  | view _ he ih => exact ih.view he
  | clean _ he ih => exact ih.clean he
  | mono _ hg ha ih => exact ih.mono hg ha

theorem Gates.congr {V : Sq A} (h : Gates P U g a) (he : U = V) : Gates P V g a :=
  he ▸ h

end LinearQFT.Circuit
