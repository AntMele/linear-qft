import UnitaryQFT.Classical.GraphSeed
import UnitaryQFT.Classical.DyadicRun

/-! Deterministic finite enumeration. At the seed size it is affordable to list each matching with both directions and check that the directions agree. This avoids an oracle for permutations. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

variable {X Y : Type} {p b n : ℕ}

def values (p : ℕ) [NeZero p] := (List.finRange p).map (ZMod.finEquiv p)
def locations (b : ℕ) : List (Ports b) :=
  (List.finRange 5).sigma fun i => List.finRange (degree b i)

theorem locations_all (i : Ports b) : i ∈ locations b := by
  rcases i with ⟨i,j⟩
  simp [locations]

@[simp] theorem locations_size (b : ℕ) : (locations b).length = D b := by
  rw [locations,List.length_sigma,D,Fintype.card_sigma]
  simp only [List.length_finRange,Fintype.card_fin]
  rw [←List.sum_toFinset (degree b) (List.nodup_finRange _)]
  simp

@[simp] theorem values_size (p : ℕ) [NeZero p] : (values p).length = p := by simp [values]
theorem values_all [NeZero p] (x : ZMod p) : x ∈ values p := by
  exact List.mem_map.mpr ⟨_,List.mem_finRange ((ZMod.finEquiv p).symm x),
    (ZMod.finEquiv p).apply_symm_apply x⟩

@[simp] theorem pair_size (xs : List X) (ys : List Y) :
    (xs.product ys).length = xs.length * ys.length := List.length_product _ _

def choices [DecidableEq X] (ys : List Y) (base : X → Y) : List X → List (X → Y)
  | [] => [base]
  | x :: xs =>
    let fs := choices ys base xs
    (fs.product ys).map fun v => Function.update v.1 x v.2

@[simp] theorem choices_size [DecidableEq X] (ys : List Y) (base : X → Y) (xs : List X) :
    (choices ys base xs).length = ys.length^xs.length := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih => simp [choices,ih,pow_succ]

theorem choices_all [DecidableEq X] (ys : List Y) (base : X → Y)
    (xs : List X) (hy : ∀ y, y ∈ ys) (hx : ∀ x, x ∈ xs) (f : X → Y) :
    f ∈ choices ys base xs := by
  have hh (zs : List X) : ∃ g ∈ choices ys base zs, ∀ x ∈ zs, g x = f x := by
    induction zs with
    | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
    | cons x zs ih =>
      obtain ⟨g,hg,he⟩ := ih
      refine ⟨Function.update g x (f x),List.mem_map.mpr ⟨(g,f x),
        List.mem_product.mpr ⟨hg,hy _⟩,rfl⟩,?_⟩
      intro i hi
      by_cases h : i = x
      · rw [h,Function.update_self]
      · rw [Function.update_of_ne h,he _ ((List.mem_cons.mp hi).resolve_left h)]
  obtain ⟨g,hg,he⟩ := hh xs
  rwa [←show g = f from funext (fun x => he _ (hx _))]

def turn (f g : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) then ⟨f,g,h.1,h.2⟩ else Equiv.refl _

def perm (n : ℕ) :=
  let fs := choices (List.finRange n) id (List.finRange n)
  (fs.product fs).map (Function.uncurry turn)

theorem perm_all (u : Equiv.Perm (Fin n)) : u ∈ perm n := by
  have ha := choices_all (List.finRange n) id (List.finRange n)
    List.mem_finRange List.mem_finRange
  refine List.mem_map.mpr ⟨(u,u.symm),List.mem_product.mpr ⟨ha _,ha _⟩,?_⟩
  simp [Function.uncurry,turn]
  exact Equiv.ext (fun _ => rfl)

@[simp] theorem perm_size (n : ℕ) : (perm n).length = n^n * n^n := by simp [perm]

end UnitaryQFT.Preprocessing.Graph.Program
