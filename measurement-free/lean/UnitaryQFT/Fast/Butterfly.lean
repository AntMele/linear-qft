import UnitaryQFT.Fast.Orthogonality

/-! Splitting the coefficient list into even and odd entries
reduces a length N transform to two transforms of length N/2. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

abbrev Signal (k : ℕ) := ℕ → R k
abbrev Words := ℕ → ℕ

def Represents (k m : ℕ) (f : Words) (x : Signal k) :=
  ∀ i < m, Holds k (f i) (x i)

def DFT (k n d : ℕ) (x : Signal k) (i : ℕ) :=
  ∑ j ∈ range (2^n), x j * (root k d ^ i)^j

def part {α : Type} (x : ℕ → α) (e j : ℕ) := x (2*j+e)

theorem split_sum {S : Type} [AddCommMonoid S] (f : ℕ → S) (m : ℕ) :
    ∑ j ∈ range (2*m), f j =
      (∑ j ∈ range m, f (2*j)) + ∑ j ∈ range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc _ 1 1,sum_range_succ,sum_range_succ,
      ih,sum_range_succ,sum_range_succ]
    rw [add_assoc (_+_),add_add_add_comm]

theorem butterfly (h : 2^(n+1)*d = 2*k) (x : Signal k) (i : ℕ) :
    DFT k (n+1) d x i =
      DFT k n (2*d) (part x 0) (i%2^n) +
      DFT k n (2*d) (part x 1) (i%2^n) * 2^(d*i) := by
  have he : root k (2*d) ^ (i%2^n) = (root k d ^ i)^2 := by
    rw [congruent (full (descend h)),root,root,mul_comm 2 d,pow_mul,←pow_mul _ 2,
      ←pow_mul _ i 2,mul_comm 2 i]
  unfold DFT
  rw [pow_succ',split_sum,he,sum_mul]
  simp only [part,Nat.add_zero,pow_succ _ (2*_),pow_mul _ 2,mul_assoc]
  simp only [root,pow_mul _ d i]

/-- Keeping the vector as data prevents a read from rerunning
the loop that fills the array. -/
structure Saved where
  length : ℕ
  data : Vector ℕ length

def atIndex (v : Saved) (i : ℕ) := if hi : i < v.length then v.data[i]'hi else 0

instance : CoeFun Saved (fun _ => Words) := ⟨atIndex⟩

@[noinline] def store (m : ℕ) (f : Words) : Saved :=
  ⟨m,Vector.ofFn fun i => f i⟩

theorem read (f : Words) {i : ℕ} (h : i < n) :
    store n f i = f i := by simp [atIndex,store,h]

theorem stored (f : Words) (x : Signal k) (h : Represents k n f x) :
    Represents k n (store n f) x := by
  intro i hi
  rw [read _ hi]
  exact h i hi

end UnitaryQFT.Preprocessing.Fast
