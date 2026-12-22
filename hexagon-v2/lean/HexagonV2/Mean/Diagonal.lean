import HexagonV2.Mean.Family
import HexagonV2.Physical.Pull
import UnitaryQFT.Synthesis.Flags

/-!
# Tests with a fourth root of unity or a rejection flag

All arithmetic producing the flag may use temporary registers. A
diagonal test preserves the registers on which it acts and thus lets
us reverse this arithmetic.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Flag := Bool × Bool × Bool

def Diag (f : A → ℂ) (g d : ℕ) := Builds (diagonal f) g d

namespace Diag

variable {f r : A → ℂ} {h : B → ℂ}

omit [Fintype A] in
theorem mono (hf : Diag f g d) (hg : g ≤ a) (hd : d ≤ b) : Diag f a b :=
  Builds.mono hf hg hd

theorem product (hf : Diag f g d) (hr : Diag r a b) :
    Diag (fun x => f x * r x) (g+a) (d+b) := by
  unfold Diag at *
  convert hf.seq hr using 1
  rw [diagonal_mul_diagonal]
  simp only [mul_comm]

theorem pre {v : A → B} (hh : Diag h a b) (hv : Computes v g d) :
    Diag (fun x => h (v x)) (145*g+a) (64*d+72+b) := by
  unfold Diag at *
  convert hv.pull (hh.right A) using 1
  ext x y
  by_cases e : x=y <;> simp [onRight_apply,e]

omit [Fintype A] in
theorem onFirst (hf : Diag f g d) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Diag (fun z : A × B => f z.1) g d := by
  unfold Diag at *
  convert hf.left B using 1
  ext ⟨x,u⟩ ⟨y,v⟩
  by_cases e : u=v <;> simp [onLeft_apply,diagonal_apply,e]

omit [Fintype A] in
theorem onSecond (hf : Diag f g d) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Diag (fun z : B × A => f z.2) g d := by
  unfold Diag at *
  convert hf.right B using 1
  ext ⟨u,x⟩ ⟨v,y⟩
  by_cases e : u=v <;> simp [onRight_apply,diagonal_apply,e]

omit [Fintype A] [Fintype B] in
theorem view {e : B ≃ A} (hf : Diag f g d) (he : Wiring e) :
    Diag (fun x => f (e x)) g d := by
  unfold Diag at *
  convert hf.view he using 1
  ext x y
  simp [diagonal_apply]

omit [Fintype A] in
theorem changeBy (hf : Diag f g d) (he : ∀ x, f x = r x) : Diag r g d :=
  (funext he : f = r) ▸ hf

theorem reject : Diag (fun x : Bool => if x then (0:ℂ) else 1) 190 81 := by
  have hh := (Computes.copy Bool).flag_test (fun b => b = false) (fun _ => Iff.rfl)
  have hv : Diag (fun b : Bool => if b = false then 1 else 0) 190 81 :=
    hh.mono (by simp) (by omega)
  exact hv.changeBy (fun x => by cases x <;> rfl)

theorem quarter : Diag (fun x : Bool => if x then Complex.I else 1) 9 9 := by
  have hh := atoms (Phase.single (1:Word 2) (by decide : 2 ≤ 3)).gate
  rw [LinearQFT.Compiler.Sign.quarter] at hh
  exact hh

theorem flag : Diag flagValue 208 99 := by
  have hs : Diag Physical.sign 9 9 := sign_gate
  have he := (reject.onFirst (Bool × Bool)).product
    (((hs.onFirst Bool).product (quarter.onSecond Bool)).onSecond Bool)
  exact he.changeBy (fun ⟨x,y,z⟩ => by cases x <;> simp [flagValue,Physical.sign])

end Diag

end HexagonV2.Mean
