import UnitaryQFT.Classical.Dyadic

/-! Clifford+T table simulation by signed integer arithmetic. Each update
materializes the output table once. The common denominator of each row
is implicit and depends only on the width and iteration count. -/
namespace UnitaryQFT.Preprocessing.Exact
open scoped ComplexConjugate
open LinearQFT Finset

namespace Coeff
variable {ι : Type}

def total (S : Finset ι) (f : ι → Coeff) : Coeff :=
  ⟨∑ i ∈ S, (f i).a, ∑ i ∈ S, (f i).b, ∑ i ∈ S, (f i).c, ∑ i ∈ S, (f i).d⟩

theorem val_total (S : Finset ι) (f : ι → Coeff) (d : ℕ) :
    (total S f).val d = ∑ i ∈ S, (f i).val d := by
  simp only [total, val, Int.cast_sum, sum_mul, sum_add_distrib, ← sum_div]

private theorem abs_total {S : Finset ι} {f : ι → ℤ} {b n : ℕ}
    (h : ∀ i, |f i| ≤ 2^b) (hs : S.card ≤ 2^n) : |∑ i ∈ S, f i| ≤ 2^(b+n) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)

theorem small_total {S : Finset ι} {f : ι → Coeff} {b n : ℕ}
    (h : ∀ i, (f i).Small b) (hs : S.card ≤ 2^n) :
    (total S f).Small (b+n) :=
  ⟨abs_total (fun i => (h i).1) hs,abs_total (fun i => (h i).2.1) hs,
    abs_total (fun i => (h i).2.2.1) hs,abs_total (fun i => (h i).2.2.2) hs⟩

end Coeff

abbrev Data (s : ℕ) := Word s → Word s → Coeff
variable {s : ℕ}
noncomputable def value (A : Data s) (d : ℕ) : Table.Data s := fun x y => (A x y).val d


def cache (A : Data s) : Data s :=
  let v := Vector.ofFn (n := 2^s) fun i => Vector.ofFn (n := 2^s) fun j => A i.val j.val
  fun x y => (v[x.val]'(x.val_lt))[y.val]'(y.val_lt)

theorem cache_eq (A : Data s) : cache A = A := by
  funext x y
  simp [cache]

def numerator (A : Data s) (x y : Word s) : Coeff :=
  Coeff.total univ fun t => (A (x+t) y).times (A t y).reflect

def avgDen (s d : ℕ) := d+d+s
def nextDen (s d : ℕ) := avgDen s d + (avgDen s d+avgDen s d) + 1

def update (A : Data s) (d : ℕ) (x y : Word s) : Coeff :=
  let z := numerator A x y
  let c := Coeff.three.scale (avgDen s d+avgDen s d)
  z.times (c.add (z.times z.reflect).neg)

theorem update_correct (A : Data s) (d : ℕ) (x y : Word s) :
    (update A d x y).val (nextDen s d) = (Table.update (value A d) x y).val := by
  have hn : (numerator A x y).val (avgDen s d) =
      (∑ t, value A d (x+t) y * conj (value A d t y)) / 2^s := by
    rw [avgDen, Coeff.val_div, numerator, Coeff.val_total]
    simp only [Coeff.val_times,Coeff.val_reflect,value]
  have hc (e : ℕ) : (Coeff.three.scale e).val e = 3 := by
    simpa only [zero_add,Coeff.val_three] using Coeff.val_scale Coeff.three 0 e
  simp only [update,nextDen,Coeff.val_div _ _ 1, pow_one, Coeff.val_times, Coeff.val_add,
    Coeff.val_neg,Coeff.val_reflect,hc,hn,Table.update,Table.Counted.amplify,
    Table.Counted.average,Table.Counted.times,Table.Counted.reflect,Table.Counted.read,
    sub_eq_add_neg]

def iterate (A : Data s) (d : ℕ) : ℕ → Data s × ℕ
  | 0 => (cache A,d)
  | j+1 =>
    let B := iterate A d j
    (cache (update B.1 B.2), nextDen s B.2)

theorem iterate_correct (A : Data s) (d j : ℕ) :
    value (iterate A d j).1 (iterate A d j).2 = (Table.iterate (value A d) j).1 := by
  induction j with
  | zero => simp [iterate,cache_eq,Table.iterate]
  | succ j ih =>
    rw [iterate,Table.iterate]
    simp only [cache_eq,← ih]
    exact funext fun x => funext fun y => update_correct _ _ x y

end UnitaryQFT.Preprocessing.Exact
