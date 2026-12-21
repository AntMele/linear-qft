import UnitaryQFT.Calibration.Bisect

/-! A charged cyclic convolution. Every call writes a coefficient
vector, so the two nested convolutions in the cubic never re-evaluate
an earlier entry. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Small
open Exact.Run

def store (f : Word s → Charged ℤ) : Charged (Poly s) :=
  let v := Vector.ofFn (n := 2^s) fun i => f i.val
  let atIdx (e : Word s) := v[e.val]'(e.val_lt)
  ⟨fun e => (atIdx e).out, ∑ e, (atIdx e).cost⟩

theorem store_out (f : Word s → Charged ℤ) :
    (store f).out = fun e => (f e).out := by funext e; simp [store]

theorem store_cost (f : Word s → Charged ℤ) {c : ℕ} (h : ∀ i, (f i).cost = c) :
    (store f).cost = 2^s*c := by simp [store,h,Word,ZMod.card]

def convolve (b : ℕ) (u v : Poly s) : Charged (Poly s) :=
  store fun i =>
    let step := fun j => Charged.mk (u j*v (i-j)) (2*trial b)
    ⟨∑ j, (step j).out,(∑ j, (step j).cost)+trial b⟩

theorem convolve_out (b : ℕ) (u v : Poly s) : (convolve b u v).out = product u v := by
  rw [convolve,store_out]
  rfl

theorem convolve_cost (b : ℕ) (u v : Poly s) :
    (convolve b u v).cost = 2^s*(2^s*(2*trial b)+trial b) := by
  rw [convolve]
  apply store_cost
  intro i
  simp [Word,ZMod.card]

theorem convolve_partial (u v : Poly s) (i : Word s) (S : Finset (Word s)) :
    |∑ j ∈ S, u j * v (i-j)| ≤ size u * size v := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [size,sum_mul]
  have h : ∑ j ∈ S, |u j| * size v ≤ ∑ j, |u j| * size v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (size_nonneg _))
  refine le_trans (sum_le_sum ?_) h
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound ..) (abs_nonneg _)

def cube (b : ℕ) (a : Poly s) (d : ℕ) : Charged (Poly s) :=
  let t := convolve b a (reflect a)
  let r := convolve b t.out a
  let w := store fun i => Charged.mk
    (3 * 2^(d+d)*a i + (-4)*r.out i) (4*trial b)
  ⟨w.out,t.cost+r.cost+w.cost⟩

theorem cube_out (b : ℕ) (a : Poly s) (d : ℕ) :
    (cube b a d).out = amplified a d := by
  simp only [cube,store_out,convolve_out]
  rfl

def build (b : ℕ) (a : Poly s) (d : ℕ) (u : Cuts) (m : ℕ) : Charged (Poly s) :=
  let h := store fun i => Charged.mk (u.poly s m i) (6*trial b)
  let z := convolve b h.out a
  let c := cube b z.out (m+d)
  ⟨c.out,h.cost+z.cost+c.cost⟩

theorem build_out (b : ℕ) (a : Poly s) (d : ℕ) (u : Cuts) (m : ℕ) :
    (build b a d u m).out = amplified (product (u.poly s m) a) (m+d) := by
  simp only [build,cube_out,convolve_out,store_out]

theorem flat_cost (f : Word s → ℤ) (c : ℕ) :
    (store fun i => Charged.mk (f i) c).cost = 2^s*c := by
  apply store_cost
  intro i
  rfl

theorem build_cost {b : ℕ} (a : Poly s) (d : ℕ) (u : Cuts) (m : ℕ) (hb : 1 ≤ b) :
    (build b a d u m).cost ≤ 10240*(2^s)^2*b^2 := by
  simp only [build,cube,convolve_cost,flat_cost]
  have he : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  calc
    _ = (6*(2^s)^2+13*2^s)*trial b := by ring
    _ ≤ 20*(2^s)^2*(512*b^2) := Nat.mul_le_mul (by nlinarith) (trial_bound b hb)
    _ = _ := by ring

end Small
end UnitaryQFT.Preprocessing.Calibration
