import UnitaryQFT.Encoding.Compute
import UnitaryQFT.Phases.Wiring

/-! A sparse layer uses one word addition per edge. A row with no
incoming edges is a projection of the constant zero and costs nothing. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X J I : Type} [Reg X] [Fintype J] [DecidableEq J] {s : ℕ}

theorem projArray {f : X → J → Word s} (h : ∀ j, Projection (fun x => f x j)) :
    Projection f := by
  rintro ⟨j,k⟩
  exact h j k

theorem projAt (j : J) : Projection (fun f : J → Word s => f j) :=
  fun k => .inr ⟨(j,k),fun _ => rfl⟩

/-- Add one source into one selected row, retaining all other rows. -/
theorem one_edge (i : J) {u : X → Word s} (hu : Projection u) :
    Computes (fun z : X × (J → Word s) => fun j => z.2 j + if j = i then u z.1 else 0)
      (addBudget s) := by
  let M := X × (J → Word s)
  have hc : Computes (fun z : M => (z,z.2 i + u z.1)) (addBudget s) := by
    simpa using (Computes.proj (Projection.self M)).pair
      (sum_words ((projAt (s := s) i).comp Projection.snd) (hu.comp Projection.fst))
  let pick : (M × Word s) → J → Word s := fun z j => if j = i then z.2 else z.1.2 j
  have hp : Projection pick := by
    apply projArray
    intro j
    by_cases h : j = i
    · simp only [pick,h, if_true]
      exact Projection.snd
    · simp only [pick,h, if_false]
      exact (projAt j).comp (Projection.snd.comp Projection.fst)
  have he : (fun z : M => fun j => z.2 j + if j = i then u z.1 else 0) =
      fun z => pick (z,z.2 i + u z.1) := by
    funext z j
    by_cases h : j = i <;> simp [h,pick]
  rw [he]
  exact hc.map hp

theorem scatter {E : Type} (S : Finset E) (target : E → J) (src : E → X → Word s)
    (hsrc : ∀ e, Projection (src e)) {b : X → J → Word s} (hb : Projection b) :
    Computes (fun x => fun j => b x j + ∑ e ∈ S, if j = target e then src e x else 0)
      (S.card * addBudget s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Computes.proj hb
  | @insert e S he ih =>
    let f := fun x => fun j => b x j + ∑ a ∈ S, if j = target a then src a x else 0
    have hc : Computes (fun x => (x,f x)) (S.card * addBudget s) := by
      simpa only [zero_add] using (Computes.proj (Projection.self X)).pair ih
    rw [card_insert_of_notMem he, Nat.succ_mul]
    have h := hc.seq (one_edge (target e) (hsrc e))
    simp only [f] at h
    simpa only [sum_insert he, add_assoc, add_comm, add_left_comm] using h

/-- The arithmetic performed by a layer is integer matrix-vector
multiplication reduced modulo the word size. -/
def applyWords [Fintype I] (A : Matrix J I ℤ) (x : I → Word s) : J → Word s :=
  fun j => ∑ i, (A j i : Word s) * x i

variable [Fintype I] [DecidableEq I]

theorem layer (A : Matrix J I ℤ) (ha : ∀ j i, A j i = 0 ∨ A j i = 1) (s : ℕ) :
    Computes (applyWords (s := s) A) (wires A * addBudget s) := by
  let edges := univ.filter (fun z : I × J => A z.2 z.1 = 1)
  have he : edges.card = wires A := by
    calc
      _ = ∑ _ ∈ edges, (1 : ℕ) := by simp
      _ = wires A := by
        unfold edges wires
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rcases ha j i with h|h <;> simp [h]
  have hc := scatter (s := s) edges Prod.snd
    (fun z => fun x : I → Word s => x z.1) (fun z => projAt z.1)
    (Projection.const (fun _ => 0))
  rw [he] at hc
  suffices applyWords (s := s) A = (fun x => fun j =>
      0 + ∑ e ∈ edges, if j = e.2 then x e.1 else 0) by rw [this]; exact hc
  funext x j
  unfold edges applyWords
  rw [zero_add, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · rcases ha j i with h|h <;> simp [h]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

end UnitaryQFT.Encoding
