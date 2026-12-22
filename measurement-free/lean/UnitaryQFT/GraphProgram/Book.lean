import UnitaryQFT.GraphProgram.Dimensions

/-! Materialize both networks at each level, with the dimensions stored in their types. The interpretation is used in the proof only. The algorithm outputs the matchings, shifts and binary port columns. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Fixed Exact.Run
variable {M p k a j s : ℕ} [NeZero M] [NeZero p]

abbrev Network (p k n : ℕ) := Net p (2^k) (Fin n) (Coord k)

def buildNet (M p k n : ℕ) [NeZero M] [NeZero p] : Network p k n :=
  let X := graph p (2^k) n (k^2)
  let A := select M (2^k) ((2*k)^10) ((2*k)^6)
  Port.assign (net X (Coord k)) A

theorem buildNet_eq (k n : ℕ) :
    buildNet M p k n = network M p k n := by
  rw [buildNet,graph_eq,select_eq]
  rfl

inductive Book (p k a : ℕ) : ℕ → Type where
  | start : Book p k a 0
  | next {i : ℕ} (prev : Book p k a i) (full : Network p k (span a i))
      (partialNet : Network p k (half a i)) : Book p k a (i+1)

def price (M p k n : ℕ) [NeZero M] [NeZero p] :=
  work M p n (2^k) ((2*k)^10) (k^2) ((2*k)^6)

def generate (M p k a : ℕ) [NeZero M] [NeZero p] : (j : ℕ) → Charged (Book p k a j)
  | 0 => ⟨.start,0⟩
  | i+1 =>
    let v := generate M p k a i
    ⟨.next v.out (buildNet M p k (span a i)) (buildNet M p k (half a i)),
      v.cost + (price M p k (span a i) + price M p k (half a i))⟩

noncomputable def Book.read (M : ℕ) [NeZero M] :
    {j : ℕ} → Book p k a j → Node M (span a j) (Coord k)
  | _,.start => bottom _ _ _
  | _,.next (i:=i) prev X Y =>
    fork (m:=half a i) rfl (twice a i) X Y (Book.read M prev)

theorem read_eq (k a j : ℕ) :
    Book.read M (generate M p k a j).out = tree M a (network M p k) j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [generate,tree]
    dsimp only [Book.read]
    rw [ih,buildNet_eq,buildNet_eq]
    rfl

noncomputable def Book.flat (M : ℕ) [NeZero M] (B : Book p k a j) :=
  (B.read M).renumber (enumeration _ _) (numbering _ _)

theorem flat_eq (k a j : ℕ) :
    Book.flat M (generate M p k a j).out = Product.Cyclic.flat M a j (network M p k) := by
  rw [Book.flat,read_eq]
  rfl

def slope (k : ℕ) := rate (2^k) ((2*k)^10) (k^2) ((2*k)^6)

theorem cost_depth (k a j : ℕ) (hm : M ≤ 2^p) (ha : 0 < a) (ht : span a j ≤ 2^p) :
    (generate M p k a j).cost ≤ (2*j)*2^(slope k*(span a j*p)) := by
  induction j with
  | zero => simp [generate]
  | succ i ih =>
    have he : span a i ≤ span a (i+1) := by rw [twice];omega
    have hu := ih (he.trans ht)
    have one {n : ℕ} (hn : 0 < n) (h : n ≤ span a i) :
        price M p k n ≤ 2^(slope k*(span a (i+1)*p)) :=
      (work_le hn (by positivity) hm (h.trans (he.trans ht)) _ _ _).trans
        (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h.trans he))))
    have h₀ := one (by unfold span half; positivity : 0 < span a i) le_rfl
    have h₁ := one (by unfold half; positivity : 0 < half a i)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    have h₂ := hu.trans (Nat.mul_le_mul_left (2*i) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left (slope k) (Nat.mul_le_mul_right p he))))
    dsimp only [generate]
    apply (Nat.add_le_add h₂ (Nat.add_le_add h₀ h₁)).trans
    rw [Nat.mul_succ,add_mul _ 2,two_mul (2^_)]

end UnitaryQFT.Preprocessing.Graph.Program
