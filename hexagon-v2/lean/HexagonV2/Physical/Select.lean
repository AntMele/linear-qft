import HexagonV2.Physical.Control
import HexagonV2.Twice.Control

/-!
# Implementing a coherently indexed family

Count the operations on the index and target together. A classical
case split on the index would give no such circuit.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Twice (select select_entry reorder reorder_entry)
variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {F G : A → Sq B}

omit [Fintype B] in
theorem Builds.reorder {e : B ≃ A} (h : Builds U g d) (he : Wiring e) :
    Builds (reorder e U) g d := by
  convert h.view he using 1
  ext x y
  exact reorder_entry _ _ _ _

def Chosen (F : A → Sq B) (g d : ℕ) := Builds (select F) g d

namespace Chosen

theorem mono (hf : Chosen F g d) (hg : g ≤ a) (hd : d ≤ b) :
    Chosen F a b := Builds.mono hf hg hd

theorem fixed (C : Type) [Reg C] [Fintype C] [DecidableEq C] (h : Builds U g d) :
    Chosen (fun _ : C => U) g d := by
  unfold Chosen
  convert h.right C using 1
  ext ⟨x,b⟩ ⟨y,c⟩
  rw [select_entry]
  simp [onRight_apply]

theorem seq (hf : Chosen F g d) (hg : Chosen G h t) :
    Chosen (fun x => G x * F x) (g+h) (d+t) := by
  unfold Chosen at *
  convert hf.seq hg using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y
  · subst y
    simp [select_entry, Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  · simp [select_entry,Matrix.mul_apply,Fintype.sum_prod_type,e,ite_mul]

theorem adj (hf : Chosen F g d) : Chosen (fun x => (F x)ᴴ) (7*g) (7*d) := by
  unfold Chosen at *
  convert hf.adjoint using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y
  · subst y; simp [select_entry]
  · simp [select_entry,e,Ne.symm e]

theorem left (hf : Chosen F g d) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Chosen (fun x => onLeft (F x) C) g d := by
  unfold Chosen at *
  convert (hf.left C).view (Wiring.assoc A B C).symm using 1
  ext ⟨x,i,u⟩ ⟨y,j,v⟩
  by_cases e : x=y <;> simp [onLeft_apply,select_entry,e]

theorem right (hf : Chosen F g d) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Chosen (fun x => onRight C (F x)) g d := by
  unfold Chosen at *
  convert (hf.left C).view (((Wiring.refl A).prod (Wiring.comm C B)).trans
    (Wiring.assoc A B C).symm) using 1
  ext ⟨x,u,i⟩ ⟨y,v,j⟩
  change _ = onLeft (select F) C ((x,i),u) ((y,j),v)
  by_cases e : x=y <;> simp [onLeft_apply,onRight_apply,select_entry,e]

theorem reindex {e : C ≃ B} (hf : Chosen F g d) (he : Wiring e) :
    Chosen (fun x => reorder e (F x)) g d := by
  unfold Chosen at *
  convert hf.view ((Wiring.refl A).prod he) using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  change _ = select F (x,e i) (y,e j)
  simp [select_entry,reorder_entry]

theorem classicalOp {f : A → Equiv.Perm B}
    (h : Moves (fun z : A × B => (z.1,f z.1 z.2)) g d) :
    Chosen (fun x => perm (f x)) g d := by
  unfold Chosen
  convert h.builds using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y <;> simp [select_entry,move,perm,e]

end Chosen
end HexagonV2.Physical
