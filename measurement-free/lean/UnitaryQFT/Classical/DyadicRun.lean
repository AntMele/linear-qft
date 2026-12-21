import UnitaryQFT.Classical.DyadicCost

/-! Instrumented integer evaluator. The counters record the bit charges
of the signed operations used to fill the two-dimensional arrays. -/
namespace UnitaryQFT.Preprocessing.Exact
open LinearQFT Finset

namespace Run

structure Charged (α : Type) where
  out : α
  cost : ℕ

variable {s : ℕ}
def term (n : ℕ) (A : Data s) (x y t : Word s) : Charged Coeff :=
  let u := A (x+t) y
  let v := (A t y).reflect
  ⟨u.times v, Fee.plus n+2*Fee.read n+Fee.reflect n+Fee.times n⟩

def average (n : ℕ) (A : Data s) (x y : Word s) : Charged Coeff :=
  let a := term n A x y
  ⟨Coeff.total univ (fun t => (a t).out),
    4 * (∑ t, ((a t).cost + Fee.add n + Fee.plus n)) + Fee.divide n⟩

def entry (n : ℕ) (A : Data s) (d : ℕ) (x y : Word s) : Charged Coeff :=
  let z := average n A x y
  let sq := z.out.times z.out.reflect
  let three := Coeff.three.scale (avgDen s d+avgDen s d)
  let c := three.add sq.neg
  ⟨z.out.times c, z.cost + (Fee.times n + Fee.reflect n) + Fee.scale n +
    (Fee.add n+Fee.reflect n) + Fee.times n + Fee.divide n + Fee.read n + 10*Fee.plus n⟩

theorem entry_cost (n : ℕ) (A : Data s) (d : ℕ) (x y : Word s) :
    (entry n A d x y).cost = Fee.entry s n := by
  simp only [entry,average,term,Fee.entry,Fee.summand,sum_const,card_univ,Word,
    ZMod.card, smul_eq_mul]
  ring

def store (f : Word s → Word s → Charged Coeff) : Charged (Data s) :=
  let v := Vector.ofFn (n := 2^s) fun i => Vector.ofFn (n := 2^s) fun j => f i.val j.val
  let atIdx (x y : Word s) := (v[x.val]'(x.val_lt))[y.val]'(y.val_lt)
  ⟨fun x y => (atIdx x y).out, ∑ x, ∑ y, (atIdx x y).cost⟩

theorem store_out (f : Word s → Word s → Charged Coeff) :
    (store f).out = fun x y => (f x y).out := by
  funext x y
  simp [store]

theorem store_cost (f : Word s → Word s → Charged Coeff) {c : ℕ}
    (h : ∀ x y, (f x y).cost = c) : (store f).cost = (2^s)^2*c := by
  simp [store,h,Word,ZMod.card]
  ring

def tables (n : ℕ) (A : Data s) (d : ℕ) : ℕ → Charged (Data s × ℕ)
  | 0 =>
    let B := store (fun x y => ⟨A x y,2*Fee.read n+2*Fee.plus n⟩)
    ⟨(B.out,d),B.cost⟩
  | j+1 =>
    let B := tables n A d j
    let C := store (entry n B.out.1 B.out.2)
    ⟨(C.out,nextDen s B.out.2),B.cost + C.cost⟩

theorem correct (n : ℕ) (A : Data s) (d j : ℕ) :
    (tables n A d j).out = iterate A d j := by
  induction j with
  | zero => simp [tables,iterate,cache_eq,store_out]
  | succ j ih =>
    simp only [tables,iterate,cache_eq,store_out,ih]
    rfl

theorem count (n : ℕ) (A : Data s) (d j : ℕ) :
    (tables n A d j).cost = (2^s)^2*(2*Fee.read n + 2*Fee.plus n + j*Fee.entry s n) := by
  induction j with
  | zero =>
    rw [tables,zero_mul,add_zero]
    exact store_cost (fun x y => ⟨A x y,2*Fee.read n+2*Fee.plus n⟩) (fun _ _ => rfl)
  | succ j ih =>
    rw [tables]
    dsimp only
    rw [ih,store_cost _ (entry_cost _ _ _)]
    ring


/-- Common storage invariant. The sums can be accumulated in any order.
The temporary product of two signed integers uses the double-width
accumulator charged by Fee.mul. -/
structure Safe (A : Data s) (d b : ℕ) : Prop where
  input : Fits A d b
  reflected : ∀ t y, (A t y).reflect.Small b
  summands : ∀ x y t, (term (b+2) A x y t).out.Small b
  accumulated : ∀ x y (S : Finset (Word s)),
    (Coeff.total S (fun t => (term (b+2) A x y t).out)).Small b
  squared : ∀ x y, let z := numerator A x y
                  (z.times z.reflect).Small b
  constant : (Coeff.three.scale (avgDen s d+avgDen s d)).Small b
  correction : ∀ x y, let z := numerator A x y
                      let c := Coeff.three.scale (avgDen s d+avgDen s d)
                      (c.add (z.times z.reflect).neg).Small b
  result : Fits (update A d) (nextDen s d) b

theorem safe (A : Data s) (d b j : ℕ) (h : Fits A d b) {i : ℕ} (hi : i < j) :
    let B := (tables (32^j*b+2) A d i).out
    Safe B.1 B.2 (32^j*b) := by
  dsimp only
  rw [correct]
  have hw : 32*(32^i*b) ≤ 32^j*b := by
    rw [←mul_assoc,←pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have f := h.iteration i
  have hn := f.pos
  have hs := f.width
  refine ⟨h.all hi.le,fun t y => ((h.all hi.le).num t y).reflect,
    fun x y t => ?_,fun x y S => ?_,fun x y => ?_,?_,fun x y => ?_,f.step.mono hw⟩
  · exact ((f.num (x+t) y).times (f.num t y).reflect).mono (by omega)
  · exact (f.partial x y S).mono (by omega)
  · exact (f.square x y).mono (by omega)
  · exact f.three.mono (by omega)
  · exact (f.three.add (f.square x y).neg).mono (by omega)

/-- The executable output agrees with Table.iterate and its bit charge
is exactly the quantity estimated in Exact.short_tables. -/
theorem simulate (A : Data s) (d b j : ℕ) (h : Fits A d b) :
    let R := tables (32^j*b+2) A d j
    value R.out.1 R.out.2 = (Table.iterate (value A d) j).1 ∧
    R.cost = work s b j ∧
    Fits R.out.1 R.out.2 (32^j*b) := by
  dsimp only
  rw [correct]
  exact ⟨iterate_correct _ _ _,count _ _ _ _,h.iteration j⟩

end Run
end UnitaryQFT.Preprocessing.Exact
