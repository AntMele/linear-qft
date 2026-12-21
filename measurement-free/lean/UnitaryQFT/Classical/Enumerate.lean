import UnitaryQFT.Classical.Gate

/-! A deterministic exhaustive search for a finite gate list.
This supplies computability for a decidable test. No efficient time
bound is claimed for the search. -/
namespace UnitaryQFT.Preprocessing.Search
variable {n g : ℕ}

def row (i : Fin n) : List (Gate n) :=
  .H i :: .T i :: (List.finRange n).flatMap fun j =>
    if h : i ≠ j then [.CNOT i j h] else []

def alphabet (n : ℕ) := (List.finRange n).flatMap row

theorem mem_alphabet (a : Gate n) : a ∈ alphabet n := by
  apply List.mem_flatMap.mpr
  cases a with
  | H i => exact ⟨i,List.mem_finRange i,by simp [row]⟩
  | T i => exact ⟨i,List.mem_finRange i,by simp [row]⟩
  | CNOT i j h =>
    refine ⟨i,List.mem_finRange i,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)⟩
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,by simp [h]⟩

/-- All gate lists of length at most g, including the empty list. -/
def enumerate (n : ℕ) : ℕ → List (List (Gate n))
  | 0 => [[]]
  | g+1 =>
    let tails := enumerate n g
    [] :: (alphabet n).flatMap fun gate => tails.map (gate :: ·)

theorem mem_enumerate (gs : List (Gate n)) :
    gs ∈ enumerate n g ↔ gs.length ≤ g := by
  induction g generalizing gs with
  | zero => simp [enumerate]
  | succ g ih =>
    cases gs with
    | nil => simp [enumerate]
    | cons a gs =>
      constructor
      · intro h
        obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ((List.mem_cons.mp h).resolve_left (by simp))
        obtain ⟨ys,hy,he⟩ := List.mem_map.mp hx
        cases he
        exact Nat.succ_le_succ ((ih _).mp hy)
      · intro h
        refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,mem_alphabet a,?_⟩)
        exact List.mem_map.mpr ⟨gs,(ih _).mpr (Nat.le_of_succ_le_succ h),rfl⟩

def find (n g : ℕ) (f : List (Gate n) → Bool) : List (Gate n) :=
  ((enumerate n g).find? f).getD []

theorem find_spec {f : List (Gate n) → Bool}
    (h : ∃ gs : List (Gate n), gs.length ≤ g ∧ f gs = true) :
    (find n g f).length ≤ g ∧ f (find n g f) = true := by
  unfold find
  cases he : (enumerate n g).find? f with
  | none =>
    obtain ⟨gs,hg,hf⟩ := h
    exact False.elim ((List.find?_eq_none.mp he) gs ((mem_enumerate gs).mpr hg) hf)
  | some gs =>
    exact ⟨(mem_enumerate gs).mp (List.mem_of_find?_eq_some he),List.find?_some he⟩

end UnitaryQFT.Preprocessing.Search
