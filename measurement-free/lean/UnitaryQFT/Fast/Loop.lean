import UnitaryQFT.Fast.Correction

/-! Running the Newton updates with an instrumented multiplier.
The product in the last line of each update is immediately shifted
right so its full width is temporary. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

variable {x y i c : ℕ} {m : Multiplier}

def precision (k : ℕ) := 3*k+3

def update (m : Multiplier) (k x y : ℕ) : Charged ℕ :=
  let r := m y y
  let s := m x r.out
  let u := m y ((3 <<< (3*k)) - s.out)
  ⟨u.out >>> (3*k+1),r.cost+s.cost+u.cost+scan (precision k)⟩

def loop (m : Multiplier) (k x : ℕ) : ℕ → Charged ℕ
  | 0 => ⟨2^k,scan (precision k)⟩
  | i+1 =>
    let r := loop m k x i
    let s := update m k x r.out
    ⟨s.out,r.cost+s.cost⟩

theorem limits (k : ℕ) :
    2*2^k ≤ 2^precision k ∧ (2*2^k)^2 ≤ 2^precision k ∧ 3*2^(3*k) ≤ 2^precision k := by
  have he : 2*2^k = 2^(k+1) := by rw [pow_succ']
  rw [he,←pow_mul]
  unfold precision
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  rw [pow_add]
  omega

theorem update_correct (hm : Valid m (precision k)) (h : Input k x)
    (hy : Accurate k x i y) : (update m k x y).out = improve k x y := by
  have hw := limits k
  have ha := Accurate.bits h hy
  have hy' := ha.trans hw.1
  have hb : y*y ≤ 2^precision k := by
    rw [←sq]
    exact (Nat.pow_le_pow_left ha 2).trans hw.2.1
  have hx := h.bits.trans (by omega : 2^k ≤ 2*2^k) |>.trans hw.1
  simp only [update,Nat.shiftLeft_eq,hm _ hy' _ hy',hm _ hx _ hb,
    hm _ hy' _ ((Nat.sub_le _ _).trans hw.2.2)]
  simp [improve,numerator,sq]

theorem loop_correct (hm : Valid m (precision k)) (h : Input k x) (i : ℕ) :
    (loop m k x i).out = sequence k x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [loop,ih,sequence]
    exact update_correct hm h (sequence_correct h i)

theorem update_budget (hm : Budget m c) (k x y : ℕ) :
    (update m k x y).cost ≤ 3*c + scan (precision k) := by
  unfold update
  dsimp only
  refine Nat.add_le_add_right ((Nat.add_le_add (Nat.add_le_add (hm ..) (hm ..)) (hm ..)).trans ?_) _
  omega

theorem loop_budget (hm : Budget m c) (k x i : ℕ) :
    (loop m k x i).cost ≤ scan (precision k)+i*(3*c+scan (precision k)) := by
  induction i with
  | zero => simp [loop]
  | succ i ih =>
    rw [Nat.succ_mul,←add_assoc,loop]
    exact Nat.add_le_add ih (update_budget hm ..)

end Newton
end UnitaryQFT.Preprocessing.Fast
