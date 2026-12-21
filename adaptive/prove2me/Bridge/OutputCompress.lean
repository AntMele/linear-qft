import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets

/-!
Grouping the workspace of the original circuit with that of the compiler.
We first express the data channel in terms of initialization and partial trace.
-/

noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit
open scoped Kronecker Matrix

variable {m n a b : ℕ} {S : Set Gate}

abbrev Ref (m n : ℕ) := Fin m × Qubits n
abbrev Mtx (m n : ℕ) := Matrix (Ref m n) (Ref m n) ℂ

def join (n a : ℕ) : Qubits n × Qubits a ≃ Qubits (n+a) where
  toFun z := Fin.append z.1 z.2
  invFun x := (fun i => x (Fin.castAdd a i), fun j => x (Fin.natAdd n j))
  left_inv := by intro z; simp
  right_inv := by intro z; exact Fin.append_castAdd_natAdd

def row (m n : ℕ) (j : Qubits a) : Matrix (Ref m n) (Ref m (n+a)) ℂ :=
  Matrix.of fun x y => if (x.1, Fin.append x.2 j) = y then 1 else 0

def blank (a : ℕ) : Qubits a := fun _ => false

theorem row_mul {I : Type} (j : Qubits a) (X : Matrix (Ref m (n+a)) I ℂ)
    (x : Ref m n) (y : I) :
    (row m n j * X) x y = X (x.1,Fin.append x.2 j) y := by
  simp [row, Matrix.mul_apply, ite_mul]

theorem mul_row {I : Type} (j : Qubits a) (X : Matrix I (Ref m (n+a)) ℂ)
    (x : I) (y : Ref m n) :
    (X * (row m n j)ᴴ) x y = X x (y.1,Fin.append y.2 j) := by
  simp [row, Matrix.mul_apply, conjTranspose_apply, apply_ite (starRingEnd ℂ), mul_ite]

theorem row_cut (j : Qubits a) (K : Matrix (Qubits (n+a)) (Qubits (n+a)) ℂ) :
    row m n j * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (row m n (blank a))ᴴ =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ancillaCompress K j := by
  ext x y
  rw [mul_row, row_mul]
  rfl

def channelList (L : List (Matrix (Qubits n) (Qubits n) ℂ)) (X : Mtx m n) :=
  (L.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * X *
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum

def initializeData (a : ℕ) (X : Mtx m n) : Mtx m (n+a) :=
  (row m n (blank a))ᴴ * X * row m n (blank a)

def reduce (n : ℕ) {a : ℕ} (X : Mtx m (n+a)) : Mtx m n :=
  ∑ j : Qubits a, row m n j * X * (row m n j)ᴴ

theorem row_list (j : Qubits a) (L : List (Matrix (Qubits (n+a)) (Qubits (n+a)) ℂ))
    (X : Mtx m n) :
    row m n j * channelList L (initializeData a X) * (row m n j)ᴴ =
      channelList (L.map fun K => ancillaCompress K j) X := by
  induction L with
  | nil => simp [channelList]
  | cons K L ih =>
    simp only [channelList,List.map_cons,List.sum_cons,Matrix.mul_add,Matrix.add_mul] at *
    rw [ih, ← row_cut]
    simp only [initializeData,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem data_eq (A : AdaptiveCircuit S (n+a)) (X : Mtx m n) :
    A.dataChannelRef m X = reduce n (A.channelRef m (initializeData a X)) := by
  unfold reduce
  change _ = ∑ j : Qubits a, row m n j * channelList A.krausList (initializeData a X) * (row m n j)ᴴ
  simp only [row_list]
  simp only [channelList, List.map_map, dataChannelRef, Function.comp_def]

theorem data_list (A : AdaptiveCircuit S (n+a)) (X : Mtx m n) :
    A.dataChannelRef m X =
      ∑ j : Qubits a, channelList (A.krausList.map fun K => ancillaCompress K j) X := by
  simp only [channelList, List.map_map, dataChannelRef, Function.comp_def]

/-- Changing only the parentheses in the wire count leaves all gates unchanged. -/
def regroup {r s : ℕ} (h : r = s) (A : AdaptiveCircuit S r) : AdaptiveCircuit S s := h ▸ A

theorem regroup_count {r s : ℕ} (h : r = s) (A : AdaptiveCircuit S r) :
    (regroup h A).maxGates = A.maxGates := by subst s; rfl

def reindexWires {r s : ℕ} (h : r = s) (K : Matrix (Qubits r) (Qubits r) ℂ) :
    Matrix (Qubits s) (Qubits s) ℂ :=
  Matrix.of fun x y => K (x ∘ Fin.cast h) (y ∘ Fin.cast h)

theorem regroup_paths {r s : ℕ} (h : r = s) (A : AdaptiveCircuit S r) :
    (regroup h A).krausList = A.krausList.map (reindexWires h) := by
  subst s
  have he : reindexWires (r := r) rfl = id := by
    funext K
    ext x y
    rfl
  rw [he,List.map_id]; rfl

theorem nested_cut (K : Matrix (Qubits (n+a+b)) (Qubits (n+a+b)) ℂ)
    (j : Qubits a) (k : Qubits b) :
    ancillaCompress (n := n) (reindexWires (Nat.add_assoc n a b) K) (Fin.append j k) =
      ancillaCompress (ancillaCompress K k) j := by
  have hb : blank (a+b) = Fin.append (blank a) (blank b) := by
    funext i
    cases i using Fin.addCases <;> simp [blank]
  ext x y
  change K (Fin.append x (Fin.append j k) ∘ Fin.cast _) (Fin.append y (blank (a+b)) ∘ Fin.cast _) =
    K (Fin.append (Fin.append x j) k) (Fin.append (Fin.append y (blank a)) (blank b))
  rw [hb, Fin.append_assoc, Fin.append_assoc]

/-- Tracing out the two workspaces separately gives exactly the data channel
of the compiled circuit with both workspaces grouped together. -/
theorem regroup_data (B : AdaptiveCircuit S (n+a+b)) (X : Mtx m n) :
    (regroup (Nat.add_assoc n a b) B).dataChannelRef m X =
      reduce n (B.dataChannelRef m (initializeData a X)) := by
  rw [data_list, regroup_paths, ← (join a b).sum_comp, Fintype.sum_prod_type, data_list]
  unfold reduce
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [row_list]
  simp only [List.map_map,Function.comp_def,show join a b (j,k) = Fin.append j k from rfl,nested_cut]

end LinearQFT.Bridge
