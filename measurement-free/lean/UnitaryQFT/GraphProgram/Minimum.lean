import UnitaryQFT.GraphProgram.Enumerate

/-! Scan a list of candidates. Duplicate presentations have no effect on the canonical output, even when none pass the test. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Finset
variable {X Y : Type} [LinearOrder Y]

def pick (key : X → Y) (inj : Function.Injective key)
    (xs : List X) (ok : X → Bool) (fallback : X) :=
  letI : LinearOrder X := LinearOrder.lift' key inj
  (xs.filter ok).min?.getD fallback

theorem pick_eq [Fintype X] (key : X → Y) (inj : Function.Injective key)
    (xs : List X) (ok : X → Bool) (fallback : X) (hall : ∀ x, x ∈ xs) :
    pick key inj xs ok fallback = first key inj ok fallback := by
  letI : LinearOrder X := LinearOrder.lift' key inj
  let s := univ.filter (fun x => ok x = true)
  have he (x : X) : x ∈ xs.filter ok ↔ x ∈ s := by simp [s,hall]
  by_cases h : s.Nonempty
  · have hm : (xs.filter ok).min? = some (s.min' h) := by
      exact List.min?_eq_some_iff.mpr ⟨(he _).mpr (s.min'_mem h),
        fun y hy => s.min'_le _ ((he _).mp hy)⟩
    rw [pick,first,dif_pos h,hm]
    rfl
  · have hm : (xs.filter ok).min? = none := by
      apply List.min?_eq_none_iff.mpr
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => h ⟨x,(he x).mp hx⟩
    rw [pick,first,dif_neg h,hm]
    rfl

variable {b n p r : ℕ} [NeZero p]

def fields (p n : ℕ) [NeZero p] := choices (values p) (fun _ => 0) (List.finRange n)

def candidates (p b n : ℕ) [NeZero p] : List (Config p b n) :=
  let es := locations b
  let fs := choices (perm n) (fun _ => Equiv.refl _) es
  let gs := choices (fields p n) (fun _ _ => 0) es
  fs.product gs

theorem candidates_all (x : Config p b n) : x ∈ candidates p b n := by
  obtain ⟨f,g⟩ := x
  exact List.mem_product.mpr ⟨choices_all _ _ _ perm_all locations_all f,
    choices_all _ _ _ (choices_all _ _ _ values_all List.mem_finRange) locations_all g⟩

@[simp] theorem candidates_size (b n : ℕ) :
    (candidates p b n).length = (n^n*n^n)^D b * (p^n)^D b := by
  simp [candidates,fields]

def tables (b r : ℕ) : List (Table b r) :=
  let rows := choices [false,true] (fun _ => false) (List.finRange r)
  choices rows (fun _ _ => false) (locations b)

theorem tables_all (x : Table b r) : x ∈ tables b r := by
  exact choices_all _ _ _ (choices_all _ _ _ (by decide) List.mem_finRange) locations_all x

@[simp] theorem tables_size (b r : ℕ) : (tables b r).length = (2^r)^D b := by
  simp [tables]

end UnitaryQFT.Preprocessing.Graph.Program
