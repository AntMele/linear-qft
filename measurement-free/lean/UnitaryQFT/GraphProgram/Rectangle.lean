import UnitaryQFT.GraphProgram.Minimum

/-! List the lifted rectangles by their two indicator vectors. The test only counts edges, squares integers and compares the two sides of the mixing bound. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Finset
variable {p b n : ℕ} [NeZero p]

def vertices (p n : ℕ) [NeZero p] := (List.finRange n).product (values p)

def sets (p n : ℕ) [NeZero p] : List (Subset p n) :=
  let v := vertices p n
  let cells := choices [false,true] (fun _ => false) v
  cells.map fun x => v.toFinset.filter (fun i => x i = true)

theorem vertices_all (x : Fin n × ZMod p) : x ∈ vertices p n :=
  List.mem_product.mpr ⟨List.mem_finRange _,values_all _⟩

theorem sets_all (S : Subset p n) : S ∈ sets p n := by
  let c (x : Fin n × ZMod p) := decide (x ∈ S)
  refine List.mem_map.mpr ⟨c,choices_all _ _ _ (by decide) vertices_all c,?_⟩
  ext i
  simp [c,vertices_all]

def rectangles (p n : ℕ) [NeZero p] : List (Rect p n) :=
  let us := sets p n
  (List.finRange 5).product (us.product us)

theorem rectangles_all (q : Rect p n) : q ∈ rectangles p n :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨sets_all _,sets_all _⟩⟩

@[simp] theorem rectangles_size (n : ℕ) :
    (rectangles p n).length = 5*(2^(n*p)*2^(n*p)) := by
  simp [rectangles,sets,vertices]

def accepts (g : ℕ) (X : Config p b n) (q : Rect p n) :=
  rectangle g X q.1 q.2.1 q.2.2

theorem test_eq (g : ℕ) (X : Config p b n) :
    ((rectangles p n).all (accepts g X)) = test g X := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,test,decide_eq_true_eq]
  exact ⟨fun h i U V => h (i,U,V) (rectangles_all _),
    fun h q _ => h q.1 q.2.1 q.2.2⟩

def graph (p b n g : ℕ) [NeZero p] : Config p b n :=
  let rs := rectangles p n
  pick key key_injective (candidates p b n) (fun X => rs.all (accepts g X))
    (fun _ => Equiv.refl _,fun _ _ => 0)

theorem graph_eq (b n g : ℕ) : graph p b n g = choose p b n g := by
  simp only [graph,test_eq,choose]
  exact pick_eq _ _ _ _ _ candidates_all

omit [NeZero p] in
theorem edge_bound (X : Config p b n) (i : Fin 5) (U V : Subset p n) :
    count X i U V ≤ V.card * degree b i := by
  rw [count]
  calc
    _ ≤ ∑ _v ∈ V, ∑ _j : Fin (degree b i), 1 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

theorem side_bound (U : Subset p n) : U.card ≤ n*p := by
  simpa [Fintype.card_prod,ZMod.card] using Finset.card_le_univ U

end UnitaryQFT.Preprocessing.Graph.Program
