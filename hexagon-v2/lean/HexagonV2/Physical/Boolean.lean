import HexagonV2.Physical.Uncompute

/-!
# Fixed Boolean functions

For a fixed number of input and output bits the resources are
bounded independently of the truth table. Only fixed arities use
this construction.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

def Local (f : A → B) : Prop := ∃ n, Computes f n n

omit [Fintype A] [Fintype B] in
theorem Computes.localCost (hf : Computes f g d) : Local f :=
  ⟨g+d,hf.mono (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩

namespace Local

theorem comp (hf : Local f) (hr : Local r) : Local (fun x => r (f x)) := by
  obtain ⟨n,hf⟩ := hf
  obtain ⟨m,hr⟩ := hr
  exact ⟨_,hf.seq hr⟩

theorem pair (hf : Local f) (hk : Local k) : Local (fun x => (f x,k x)) := by
  obtain ⟨n,hf⟩ := hf
  obtain ⟨m,hk⟩ := hk
  exact ⟨_,hf.fork hk⟩

theorem read (h : Projection f) : Local f := by
  have hh : Moves (toggle f) (9*width B) (9*width B) :=
    Moves.atom (copy_subset (P:=3) h univ)
  exact ⟨_,.direct hh (by omega) (toggle_zero _)⟩

theorem constant (A : Type) [Reg A] [Fintype A] [DecidableEq A] (b : B) :
    Local (fun _ : A => b) := read (Projection.const _)

theorem negation : Local (fun b => !b) := by
  have hx : Moves (fun b => !b) 9 9 := Moves.atom Reversible.x
  exact (Computes.direct ((duplicate Bool).seq (hx.right Bool))
    (by simp) (f:=fun b => !b) (by intro x; simp only [toggle,xorSubset_zero])).localCost

theorem combine : Local (fun b : Bool × Bool => b.1 && b.2) := by
  have hx : Moves ccx (9*19) (9*19) := Moves.atom (toffoli le_rfl)
  exact ⟨_,Computes.direct hx (by simp) (by intro x; simp [ccx])⟩

theorem both {f g : A → Bool} (hf : Local f) (hg : Local g) :
    Local (fun x => f x && g x) := (hf.pair hg).comp combine

theorem either {f g : A → Bool} (hf : Local f) (hg : Local g) :
    Local (fun x => f x || g x) := by
  simpa using ((hf.comp negation).both (hg.comp negation)).comp negation

theorem matchBit (a : A) (i : Pos A) :
    Local (fun x : A => decide (atBit x i = atBit a i)) := by
  have hi : Local (fun x : A => atBit x i) :=
    read (fun _ => .inr ⟨i,fun _ => rfl⟩)
  cases h : atBit a i
  · simpa using hi.comp negation
  · simpa using hi

theorem matchesAt (a : A) (S : Finset (Pos A)) :
    Local (fun x : A => decide (∀ i ∈ S, atBit x i = atBit a i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using constant A true
  | insert i S _ ih =>
    simpa [Finset.forall_mem_insert] using (matchBit a i).both ih

theorem test (a : A) : Local (fun x : A => decide (x = a)) := by
  have he (x : A) : (∀ i, atBit x i = atBit a i) ↔ x = a :=
    ⟨bit_ext,by rintro rfl; simp⟩
  simpa [he] using matchesAt a univ

theorem anyMatch (S : Finset A) : Local (fun x => decide (x ∈ S)) := by
  induction S using Finset.induction_on with
  | empty => simpa using constant A false
  | insert i S _ ih => simpa using (test i).either ih

theorem boolean (f : A → Bool) : Local f := by
  have h := anyMatch (univ.filter (fun x => f x = true))
  simpa using h

end Local
end HexagonV2.Physical
