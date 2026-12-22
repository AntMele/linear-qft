import HexagonV2.Lookup.Comparator

/-!
# Layered sorting networks

Each layer has a bounded cost per record and permutes the records.
The auxiliary occupancy invariant makes the description length of
the sort independent of all the occupied records' keys and payloads.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

structure Layer (A : Type) [Reg A] [DecidableEq A] (n b : ℕ) where
  act : Table A n → Table A n
  cost : Computes act (n*b) b
  perm : ∀ x, Permutes x (act x)
  marks : ∀ x y, Same x y → Same (act x) (act y)

abbrev Layers (A : Type) [Reg A] [DecidableEq A] (n b : ℕ) := List (Layer A n b)

def execute (ls : Layers A n b) (x : Table A n) :=
  ls.foldl (fun x c => c.act x) x

omit [Fintype A] in
@[simp] theorem execute_nil (x : Table A n) : execute (b:=b) [] x = x := rfl

omit [Fintype A] in
@[simp] theorem execute_cons (c : Layer A n b) (ls : Layers A n b) (x : Table A n) :
    execute (c::ls) x = execute ls (c.act x) := rfl

omit [Fintype A] in
@[simp] theorem execute_append (ls rs : Layers A n b) (x : Table A n) :
    execute (ls ++ rs) x = execute rs (execute ls x) := List.foldl_append

omit [Fintype A] in
theorem execute_perm (ls : Layers A n b) (x : Table A n) : Permutes x (execute ls x) := by
  induction ls generalizing x with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons c ls ih => exact (c.perm x).trans (ih _)

omit [Fintype A] in
theorem execute_same (ls : Layers A n b) (x y : Table A n) (h : Same x y) :
    Same (execute ls x) (execute ls y) := by
  induction ls generalizing x y with
  | nil => exact h
  | cons c ls ih => exact ih _ _ (c.marks x y h)

def Layer.twice (c : Layer A n b) : Layer A (n+n) b where
  act x := splice (c.act (x ∘ L)) (c.act (x ∘ R))
  cost := by
    have hc := ((c.cost.tensor c.cost).input (cut_layout (Cell A) n)).output
      (cut_layout (Cell A) n).symm
    rw [add_mul]
    rw [max_self] at hc
    exact hc
  perm x := join_perm x (c.perm _) (c.perm _)
  marks x y h := by
    intro i
    rcases sides i with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp only [splice_L]
      exact c.marks _ _ (fun j => h (L j)) i
    · simp only [splice_R]
      exact c.marks _ _ (fun j => h (R j)) i

theorem execute_twice (ls : Layers A n b) (x : Table A (n+n)) :
    execute (ls.map Layer.twice) x =
      splice (execute ls (x ∘ L)) (execute ls (x ∘ R)) := by
  induction ls generalizing x with
  | nil =>
    funext j
    rcases sides j with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp
  | cons c ls ih =>
    rw [List.map_cons,execute_cons,ih]
    simp [Layer.twice,Function.comp_def]

def comparing {key : Cell A → Word q} (hk : LastBlank key)
    (hc : Computes (cmp key) b b) (n : ℕ) : Layer A (n+n) b where
  act := compareLayer key
  cost := layer_cost _ _ hc
  perm := layer_perm _
  marks := layer_same hk

def reflectRight (A : Type) [Reg A] [Fintype A] [DecidableEq A] (n : ℕ)
    (hb : 10*(width A+1) ≤ b) : Layer A (n+n) b where
  act x := splice (x ∘ L) (x ∘ R ∘ Fin.rev)
  cost := by
    have hp := Scan.take_cost (Cell A) (Function.injective_id (α:=Fin n))
    have hr := Scan.take_cost (Cell A) (Fin.revPerm (n:=n)).injective
    have h := ((hp.tensor hr).input (cut_layout (Cell A) n)).output (cut_layout (Cell A) n).symm
    refine h.mono ?_ ?_
    · simp only [Cell,Fintype.card_fin,width_prod,width_bool]
      rw [add_mul]
      exact Nat.add_le_add (by convert Nat.mul_le_mul_left n hb using 1; ring)
        (by convert Nat.mul_le_mul_left n hb using 1; ring)
    · omega
  perm x := join_perm x ⟨Equiv.refl _,fun _ => rfl⟩ ⟨Fin.revPerm,fun _ => rfl⟩
  marks x y h := by
    intro j
    rcases sides j with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp only [splice_L]; exact h _
    · simp only [splice_R]; exact h _

end HexagonV2.Lookup
