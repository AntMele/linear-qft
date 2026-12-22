import HexagonV2.Depth.Gates

/-!
# Circuits with arbitrary one- and two-qubit gates

The gate alphabet can be infinite. The only restrictions are unitarity
and support on at most two physical wires.
-/
noncomputable section
namespace HexagonV2
open Matrix UnitaryQFT.Preprocessing UnitaryQFT.Precision
open LinearQFT (Sq IsIso)

structure Model (ι : Type) (w : ℕ) where
  wires : ι → Finset (Fin w)
  mat : ι → Sq (Bits w)
  arity : ∀ i, (wires i).card ≤ 2
  iso : ∀ i, IsIso (mat i)
  locality : ∀ i, Supported (wires i) (mat i)

variable {ι : Type} {w : ℕ}

/-- The concrete alphabet on numbered wires. -/
def discreteModel (w : ℕ) : Model (Gate w) w :=
  ⟨touches,Gate.matrix,touches_le,fun i => i.alphabet.discrete.iso,gate_support⟩

namespace Model
variable (M : Model ι w)

def eval : List ι → Sq (Bits w)
  | [] => 1
  | g::gs => eval gs * M.mat g

def area : List ι → Finset (Fin w)
  | [] => ∅
  | g::gs => M.wires g ∪ area gs

def layer (l : List ι) := l.Pairwise (fun i j => Disjoint (M.wires i) (M.wires j))

/-- The two-qubit count charges nothing for single-qubit gates. -/
def pairCost (g : ι) := (M.wires g).card - 1
def pairs (l : List ι) := (l.map M.pairCost).sum

theorem pair_le (g : ι) : M.pairCost g ≤ 1 := by
  unfold pairCost; have := M.arity g; omega

@[simp] theorem eval_append (l k : List ι) : M.eval (l ++ k) = M.eval k * M.eval l := by
  induction l with
  | nil => simp [eval]
  | cons g l ih => simp only [List.cons_append,eval,ih,Matrix.mul_assoc]

theorem unitary (l : List ι) : IsIso (M.eval l) := by
  induction l with
  | nil => intro v; simp [eval]
  | cons g l h => exact h.mul (M.iso g)

theorem layer_cons (i : ι) (l : List ι) :
    M.layer (i::l) ↔ Disjoint (M.wires i) (M.area l) ∧ M.layer l := by
  have he : (∀ j ∈ l, Disjoint (M.wires i) (M.wires j)) ↔ Disjoint (M.wires i) (M.area l) := by
    induction l with
    | nil => simp [area]
    | cons j l ih => simp only [List.forall_mem_cons,ih,area,Finset.disjoint_union_right]
  rw [layer,List.pairwise_cons,he]; rfl

def adjoint : Model ι w :=
  ⟨M.wires,fun i => (M.mat i)ᴴ,M.arity,fun i => UnitaryQFT.adj_iso (M.iso i),
    fun i => (M.locality i).adj⟩

theorem reverse_eval (l : List ι) : M.adjoint.eval l.reverse = (M.eval l)ᴴ := by
  induction l with
  | nil => simp [eval]
  | cons i l ih =>
    rw [List.reverse_cons,eval_append,ih,eval,eval,eval,Matrix.one_mul,conjTranspose_mul]
    rfl

theorem reverse_layer {l : List ι} (h : M.layer l) : M.adjoint.layer l.reverse := by
  rw [layer,List.pairwise_reverse]
  exact List.Pairwise.imp (fun h => Disjoint.symm h) h

@[simp] theorem reverse_pairs (l : List ι) : M.adjoint.pairs l.reverse = M.pairs l := by
  rw [pairs,List.map_reverse,List.sum_reverse]; rfl

end Model

theorem discrete_eval (l : List (Gate w)) : (discreteModel w).eval l = run l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Model.eval,ih,run]; rfl

end HexagonV2
