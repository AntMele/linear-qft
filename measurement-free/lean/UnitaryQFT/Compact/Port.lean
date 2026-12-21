import UnitaryQFT.Outer.Input

/-! A marked input can move to an adjacent output as soon as it is the only marked input incident to that output. Ties among such outputs are settled by port number. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}


abbrev Ports (m n d : ℕ) := Fin m → Fin d → Fin n
abbrev Marks (m : ℕ) := Fin m → Bool
abbrev Edges (m d : ℕ) := Fin m × Fin d → Bool

def graph (a : Ports m n d) : Graph m n := ⟨fun i => univ.image (a i)⟩

theorem memCol (a : Ports m n d) (i : Fin m) (j : Fin n) :
    j ∈ (graph a).col i ↔ ∃ k, a i k = j := by simp [graph]

def support (x : Marks m) := univ.filter (fun i => x i = true)

@[simp] theorem active (x : Marks m) (i : Fin m) : i ∈ support x ↔ x i = true := by
  simp [support]

variable (a : Ports m n d) (x : Marks m)

def free (j : Fin n) : Bool := decide ((support x ∩ (graph a).row j).card = 1)

def first (i : Fin m) (l : Fin d) : Bool :=
  x i && free a x (a i l) && decide (∀ q : Fin d, q < l → free a x (a i q) = false)

def retired (i : Fin m) : Bool :=
  decide (∃ l, free a x (a i l) = true)

def rest (i : Fin m) := x i && !retired a x i

@[simp] theorem chosen (i : Fin m) (l : Fin d) :
    first a x i l = true ↔ x i = true ∧ free a x (a i l) = true ∧
      ∀ q : Fin d, q < l → free a x (a i q) = false := by simp [first,and_assoc]

theorem remainder (i : Fin m) :
    rest a x i = true ↔ x i = true ∧ ∀ l, free a x (a i l) = false := by
  simp [rest,retired]

theorem shrinks : support (rest a x) ⊆ support x := by
  intro i hi
  exact (active _ _).mpr (((remainder a x i).mp ((active _ _).mp hi)).1)

theorem one_choice (i : Fin m) {l q : Fin d}
    (hl : first a x i l = true) (hq : first a x i q = true) : l = q := by
  rw [chosen] at hl hq
  rcases lt_trichotomy l q with h|h|h
  · have := hq.2.2 _ h
    simp [hl.2.1] at this
  · exact h
  · have := hl.2.2 _ h
    simp [hq.2.1] at this

theorem has_choice (i : Fin m) (hi : x i = true) (hr : rest a x i = false) :
    ∃ l, first a x i l = true := by
  let S := univ.filter (fun l => free a x (a i l) = true)
  have he : S.Nonempty := by
    simpa [S,Finset.Nonempty,rest,hi,retired] using hr
  have hl := mem_filter.mp (S.min'_mem he)
  refine ⟨_,(chosen a x i (S.min' he)).mpr ⟨hi,hl.2,?_⟩⟩
  intro l h
  by_contra! h'
  exact h.not_ge (S.min'_le l (mem_filter.mpr ⟨mem_univ _,by simpa using h'⟩))

end Compact

end UnitaryQFT.Preprocessing.Wired
