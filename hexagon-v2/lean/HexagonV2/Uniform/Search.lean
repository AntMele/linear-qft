import HexagonV2.Uniform.Layers
import UnitaryQFT.Classical.Uniform

/-!
# Finding a legal schedule at fixed budgets

The exact test from the serial generator retains the auxiliary wires.
We additionally check that a candidate admits the requested depth.
The search visits one prefix at a time and stops on its first success.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

/-- The gate list is obtained by concatenating the reported layers. -/
structure Plan (w : ℕ) where
  aux : ℕ
  layers : List (List (Gate (w+aux)))

def Plan.gates (o : Plan w) := o.layers.flatten

theorem Plan.scheduled (o : Plan w) (hl : ∀ l ∈ o.layers, Legal l)
    (hd : o.layers.length ≤ d) : Scheduled o.gates d :=
  ⟨o.layers,rfl,hl,hd⟩

private theorem found {B : Type} {l : List A} {x : A} {f : A → Option B}
    (hx : x ∈ l) (h : (f x).isSome) : (l.findSome? f).isSome := by
  cases hs : l.findSome? f with
  | none =>
    rw [List.findSome?_eq_none_iff.mp hs x hx] at h
    contradiction
  | some _ => rfl

/-- Try the current prefix, then extend it in alphabet order. -/
def walk (test : List (Gate w) → Bool) : ℕ → List (Gate w) → Option (List (Gate w))
  | 0, xs => if test xs then some xs else none
  | g+1, xs => if test xs then some xs else
      (Search.alphabet w).findSome? fun v => walk test g (xs ++ [v])

variable {test : List (Gate w) → Bool} {xs ys : List (Gate w)}

theorem walk_sound (h : walk test g xs = some ys) :
    ys.length ≤ xs.length + g ∧ test ys = true := by
  induction g generalizing xs with
  | zero =>
    rw [walk] at h
    split at h
    · cases h; exact ⟨le_rfl,by assumption⟩
    · contradiction
  | succ g ih =>
    rw [walk] at h
    split at h
    · cases h; exact ⟨Nat.le_add_right _ _,by assumption⟩
    · obtain ⟨_,v,_,_,hv,_⟩ := List.findSome?_eq_some_iff.mp h
      obtain ⟨hl,ht⟩ := ih (xs:=xs++[v]) hv
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      exact ⟨by omega,ht⟩

theorem walk_complete (hl : ys.length ≤ g) (ht : test (xs ++ ys)) :
    (walk test g xs).isSome := by
  induction g generalizing xs ys with
  | zero =>
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [hy,List.append_nil] at ht
    simp [walk,ht]
  | succ g ih =>
    rw [walk]
    split
    · rfl
    · cases ys with
      | nil => simp at ht; contradiction
      | cons v ys =>
        apply found (Search.mem_alphabet v)
        exact ih (xs:=xs++[v]) (ys:=ys) (Nat.le_of_succ_le_succ hl) (by simpa using ht)

variable (D : TargetData A n w)

def fixed (m g d a : ℕ) : Option (Plan w) :=
  let test (xs : List (Gate (w+a))) := fits xs d && D.accept m xs
  (walk test g []).map fun xs => ⟨a,arrange xs d⟩

def scan (m g d : ℕ) : Option (Plan w) :=
  (List.range (g+1)).findSome? (fixed D m g d)

variable {D}

theorem scan_sound {o : Plan w} (h : scan D m g d = some o) :
    o.aux ≤ g ∧ o.gates.length ≤ g ∧ o.layers.length ≤ d ∧
    (∀ y ∈ o.layers, Legal y) ∧ D.accept m o.gates = true := by
  obtain ⟨l,a,r,hl,he,_⟩ := List.findSome?_eq_some_iff.mp h
  have ha : a ∈ List.range (g+1) := by rw [hl]; simp
  obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hg,ht⟩ := walk_sound hx
  obtain ⟨hd,hv⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hy,hh⟩ := arrange_spec xs d
  change a ≤ g ∧ (arrange xs d).flatten.length ≤ g ∧
    (arrange xs d).length ≤ d ∧ _ ∧ D.accept m (arrange xs d).flatten = true
  rw [arrange_complete (fits_iff.mp hd)]
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp ha),by simpa using hg,hh,hy,hv⟩

theorem scan_complete {xs : List (Gate (w+a))} (ha : a ≤ g) (hg : xs.length ≤ g)
    (hd : Scheduled xs d) (ht : D.accept m xs = true) :
    (scan D m g d).isSome := by
  apply found (List.mem_range.mpr (Nat.lt_succ_of_le ha))
  unfold fixed
  simp only [Option.isSome_map]
  apply walk_complete (ys:=xs) hg
  exact Bool.and_eq_true_iff.mpr ⟨fits_iff.mpr hd,ht⟩

end HexagonV2.Uniform
