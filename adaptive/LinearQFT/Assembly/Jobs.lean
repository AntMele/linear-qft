import LinearQFT.Assembly.Transfer

/-!
The consumer needs only a width and a start address for a block, or
two slices for a coupling. These descriptors never depend on outcomes.
-/

namespace LinearQFT.Assembly
open Circuit Resource Blocks

inductive Job
  | transform (x : Span) (a : ℕ)
  | couple (u v : Slice)
deriving DecidableEq, Repr

def Job.bounded (p : ℕ) : Job → Prop
  | .transform _ a => a ≤ p
  | .couple .. => True

noncomputable def Job.traces (p : ℕ) (c : Cell) : Job → Traces
  | .transform x a => traceOf (blockTape (a := a) (p := p) x c)
  | .couple u v => traceOf (coupleTape (p := p) c u v)

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {x : Frame A} {y : Frame B} {P p a b q n L : ℕ} {s : Slot p A} {j : Job}

theorem Job.budget (hp : p ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (hj : j.bounded p) (c : Cell) :
    Within P (150*p) (j.traces p c) := by
  cases j with
  | transform x a =>
    exact (Within.all (block_budget (a := a) hj hp h3 x c)).enlarge (by omega)
  | couple u v => exact (Within.all (couple_budget hp h3 c u v)).enlarge (by omega)

structure Matches (x : Frame A) (s : Slot p A) (j : Job) : Prop where
  bounded : j.bounded p
  use : ∀ {S : Set Wire}, work p ⊆ S → ∀ c : Cell, Realizes S (S ∪ Set.range (cell c p))
    (pair x (cell c p)) x s.use (j.traces p c)

namespace Matches

theorem block (x : Span) (ha : a ≤ p) :
    Matches (word x a) (Inject.blockSlot a p) (.transform x a) :=
  ⟨ha,fun hw c => (block_correct hw ha x c).realizes⟩

theorem adjacent (x y : Span) (b q : ℕ) :
    Matches (pair (word x b) (word y q)) (Inject.adjacentSlot b q)
      (.couple (upper x b q) (lower y b q)) :=
  ⟨trivial,fun hw c =>
    (couple_correct (work_arithmetic hw) c (adjacent_inputs x y b q)).realizes⟩

theorem view (h : Matches x s j) {e : B ≃ A} (he : View e y x) : Matches y (s.coords e) j :=
  ⟨h.bounded,fun hw c => (h.use hw c).view he (he.prod (View.refl _))⟩

theorem right (h : Matches x s j) (y : Frame B) : Matches (pair y x) (s.right B) j :=
  ⟨h.bounded,fun hw c => ((h.use hw c).right y).view (View.refl _) (View.assoc _ _ _)⟩

theorem left (h : Matches x s j) (y : Frame B) : Matches (pair x y) (s.left B) j :=
  (h.right y).view (View.comm x y)

end Matches

def jobs (x : Span) : {n L : ℕ} → Layout b n L → List Job
  | a, _, .last .. => [.transform x a]
  | _, _, .more (q := q) _ s =>
    .transform (x.drop q) b :: .couple (upper (x.drop q) b q) (lower x b q) :: jobs x s

abbrev Aligned (x : Frame A) (l : List (Slot p A)) (r : List Job) :=
  List.Forall₂ (Matches x) l r

namespace Aligned
variable {l : List (Slot p A)} {r : List Job}

theorem map {f : Slot p A → Slot p B} (h : Aligned x l r)
    (hf : ∀ {s j}, Matches x s j → Matches y (f s) j) : Aligned y (l.map f) r := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf h) ih

theorem small (h : Aligned x l r) : ∀ j ∈ r, Job.bounded p j := by
  induction h with
  | nil => simp
  | cons h _ ih => simpa only [List.forall_mem_cons] using And.intro h.bounded ih

theorem schedule (x : Span) (s : Layout b n L) :
    Aligned (word x n) s.schedule (jobs x s) := by
  induction s with
  | @last a ha hab =>
    rw [Layout.schedule,jobs]
    exact .cons (Matches.block x (by omega)) .nil
  | @more q l hb t ih =>
    rw [Layout.schedule,jobs]
    have first := (Matches.block (x.drop q) (show b ≤ 2*b by omega)).left (word x q)
    have second := Matches.adjacent (x.drop q) x b q
    have rest := map (f := Slot.right (Word b)) ih (fun h => h.right (word (x.drop q) b))
    exact map (.cons first (.cons second rest)) (fun h => h.view (View.join x b q).symm)

theorem take (h : Aligned x l r) (k : ℕ) : Aligned x (l.take k) (r.take k) := by
  induction h generalizing k with
  | nil => simp [Aligned]
  | cons h _ ih =>
    cases k with
    | zero => exact .nil
    | succ k => exact .cons h (ih k)

theorem drop (h : Aligned x l r) (k : ℕ) : Aligned x (l.drop k) (r.drop k) := by
  induction h generalizing k with
  | nil => simp [Aligned]
  | cons h t ih =>
    cases k with
    | zero => exact .cons h t
    | succ k => exact ih k

end Aligned
end LinearQFT.Assembly
