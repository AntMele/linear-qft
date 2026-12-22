import UnitaryQFT.GraphProgram.Volume

/-! Count the intermediate rows of the Cartesian products as well as the final rows. All fields are assigned by lists of point updates, with at most one lookup per index. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

variable {p n M b r : ℕ} [NeZero p] [NeZero M]

/-- At each step read the old rows and emit all extensions. -/
def populate (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => populate q k + q^k + q^(k+1)

theorem populate_le (q d : ℕ) (hq : 0 < q) :
    populate q d ≤ (2*d+1)*q^d := by
  induction d with
  | zero => simp [populate]
  | succ k ih =>
    rw [populate]
    have h : q^k ≤ q^(k+1) := Nat.pow_le_pow_right hq (Nat.le_succ k)
    apply (Nat.add_le_add (Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ h)) h)
      (Nat.le_refl _)).trans
    exact le_of_eq (by ring)

def graphRows (p b n : ℕ) :=
  populate n n + (n^n*n^n) + populate p n +
  populate (n^n*n^n) (D b) + populate (p^n) (D b) + populate 2 (n*p)

def tableRows (M b r : ℕ) :=
  populate 2 r + populate (2^r) (D b) + populate M r + populate M (D b)

theorem D_pos (hb : 0 < b) : 0 < D b := by
  have hh : degree b 0 = b^2 := rfl
  exact lt_of_lt_of_le (by rw [hh];positivity) (degree_le b 0)

theorem graph_rows_bound (hn : 0 < n) (hb : 0 < b) {W : ℕ}
    (hN : n*p ≤ W) (hD : D b ≤ W) :
    graphRows p b n ≤ 6*((2*W+1)*graphCount p b n) := by
  have hp := NeZero.pos p
  have h := (Nat.le_mul_of_pos_right n hp).trans hN
  let V := graphCount p b n
  let x := n^n*n^n
  let y := p^n
  let z := 2^(n*p)
  have he : V = (x^D b * y^D b)*(1+5*(z*z)) := by
    rw [show V = graphCount p b n by rfl,graphCount,candidates_size,rectangles_size]
  have hx : 0 < x := by unfold x;positivity
  have hy : 0 < y := by unfold y;positivity
  have hz : 0 < z := by unfold z;positivity
  have ha : x^D b * y^D b ≤ V := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h₁ := (Nat.le_mul_of_pos_right (x^D b) (by positivity : 0 < y^D b)).trans ha
  have h₂ := (Nat.le_mul_of_pos_left (y^D b) (by positivity : 0 < x^D b)).trans ha
  have h₃ : z ≤ V := by
    rw [he]
    exact (Nat.le_mul_of_pos_right z hz).trans (le_trans (by omega : z*z ≤ 1+5*(z*z))
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have h₄ : x ≤ V := (Nat.le_self_pow (D_pos hb).ne' _).trans h₁
  have h₅ : y ≤ V := (Nat.le_self_pow (D_pos hb).ne' _).trans h₂
  have h₆ : n^n ≤ V := (Nat.le_mul_of_pos_right _ (by positivity : 0 < n^n)).trans h₄
  have h₇ : x ≤ (2*W+1)*V := h₄.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hr {u q : ℕ} (hu : u ≤ W) (hq : 0 < q) (hv : q^u ≤ V) :
      populate q u ≤ (2*W+1)*V :=
    (populate_le q u hq).trans (Nat.mul_le_mul (by omega) hv)
  have hf := hr h hn h₆
  have hs := hr h hp h₅
  have ht := hr hD hx h₁
  have hu := hr hD hy h₂
  have hv := hr hN (by decide : 0 < 2) h₃
  change populate n n + x + populate p n + populate x (D b) + populate y (D b) +
    populate 2 (n*p) ≤ 6*((2*W+1)*V)
  omega

theorem table_rows_bound (hb : 0 < b) {W : ℕ} (hr : r ≤ W) (hD : D b ≤ W) :
    tableRows M b r ≤ 4*((2*W+1)*tableTests M b r) := by
  let V := tableTests M b r
  let Q := (2^r)^D b
  have hm := NeZero.pos M
  have he : V = Q*(1+(5*M^r+M^D b)) := table_count _ _ _
  have h₀ : 0 < Q := by unfold Q; positivity
  have h₁ : Q ≤ V := by rw [he];exact Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : 1+(5*M^r+M^D b) ≤ V := by rw [he];exact Nat.le_mul_of_pos_left _ h₀
  have h₃ : 2^r ≤ V := (Nat.le_self_pow (D_pos hb).ne' _).trans h₁
  have ha {u q : ℕ} (hu : u ≤ W) (hq : 0 < q) (hv : q^u ≤ V) :
      populate q u ≤ (2*W+1)*V :=
    (populate_le q u hq).trans (Nat.mul_le_mul (by omega) hv)
  have hf := ha hr (by decide : 0 < 2) h₃
  have hs := ha hD (by positivity : 0 < 2^r) h₁
  have ht := ha hr hm (by omega)
  have hu := ha hD hm (by omega)
  unfold tableRows
  change _ ≤ 4*((2*W+1)*V)
  omega

end UnitaryQFT.Preprocessing.Graph.Program
