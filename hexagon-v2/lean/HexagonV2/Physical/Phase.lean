import HexagonV2.Physical.Constants
import HexagonV2.Physical.Control
import HexagonV2.Arithmetic.Test

/-!
# Computing a phase and uncomputing its control

The sign of the whole operator matters for a controlled circuit.
The scalar minus sign is therefore implemented explicitly.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Arithmetic

def sign (x : Bool) : ℂ := if x then -1 else 1

theorem Computes.phase {f : A → Bool} (hf : Computes f g d)
    {z : Bool → ℂ} (h : Builds (diagonal z) a b) :
    Builds (diagonal (fun x => z (f x))) (36*g+a+1) (16*d+18+b) := by
  let k := fun x : A × Bool => (x.1,x.2 ^^ f x.1)
  have hc : Builds (move k) (18*g) (8*d+9) := hf.flag.builds
  have hh : onRight A (diagonal z) = diagonal (fun x : A × Bool => z x.2) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    by_cases he : x=y <;> simp [onRight_apply,diagonal_apply,he]
  have hz := h.right A
  rw [hh] at hz
  have hu := ((hc.seq hz).seq hc).hide
  rw [width_bool] at hu
  have he : (move k * (diagonal (fun x : A × Bool => z x.2) * move k)).submatrix
      (fun i => (i,zeros Bool)) (fun j => (j,zeros Bool)) = diagonal (fun x => z (f x)) := by
    ext i j
    rw [submatrix_apply,← Matrix.mul_assoc,move_col,Matrix.mul_diagonal]
    by_cases e : i=j <;> simp [k,move,e]
  rw [he] at hu
  exact hu.mono (by omega) (by omega)

theorem sign_gate : Builds (diagonal sign) 9 9 := by
  have hh := atoms (Phase.single (1:Word 1) (by decide : 1 ≤ 3)).gate
  rw [minus_one] at hh
  exact hh

theorem Computes.signPhase {f : A → Bool} (hf : Computes f g d) :
    Builds (diagonal (fun x => sign (f x))) (36*g+10) (16*d+27) :=
  (hf.phase sign_gate).mono (by omega) (by omega)

theorem Builds.neg (h : Builds U g d) : Builds (-U) (g+334) (d+171) := by
  have hm := (Computes.const A true).signPhase
  have he : diagonal (fun _ : A => sign true) * U = -U := by
    ext i j
    simp [Matrix.diagonal_mul,sign]
  exact he ▸ h.seq hm

omit [Reg A] [Reg B] [Fintype B] in
theorem flip_entry (z : B) :
    flipZero (init A z) = onRight A (diagonal (fun x => sign (decide (x=z)))) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases e : i=j <;> by_cases hu : u=z <;> by_cases hv : v=z <;>
    simp [flipZero,Matrix.mul_apply,init,appendKet,Matrix.one_apply,onRight_apply,
      diagonal_apply,sign,e,hu,hv,mul_ite] <;> (try split_ifs) <;> norm_num
  all_goals grind

theorem workspace_flip {c : ℕ} (ht : Tester c) (A B : Type)
    [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Builds (flipZero (init A (zeros B))) (36*(c*(width B+1))+10)
      (16*(c*(Nat.clog 2 (width B)+1))+27) := by
  rw [flip_entry]
  exact (clear_cost ht B).signPhase.right A

end HexagonV2.Physical
