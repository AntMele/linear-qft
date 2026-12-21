import UnitaryQFT.Listing.Hadamard

/-! Compile a controlled circuit by a single pass through the original
list. The scratch wire starts at zero and is returned to zero after
each instruction. The input wires need no initialization. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}


structure Site (n N : ℕ) where
  data : Fin n ↪ Fin N
  flag : Fin N
  temp : Fin N
  sep : flag ≠ temp
  control : ∀ i, flag ≠ data i
  clean : ∀ i, data i ≠ temp

variable {N : ℕ} (p : Site n N)

def single : Gate n → List (Gate N)
  | .H i => ch p.flag (p.data i) (p.control i)
  | .T i => ct p.flag (p.data i) p.temp (p.control i) p.sep (p.clean i)
  | .CNOT i j h => toff p.flag (p.data i) (p.data j) (p.control i) (p.control j)
      (p.data.injective.ne h)

def compile (gs : List (Gate n)) := gs.flatMap (single p)

theorem one_length (g : Gate n) : (single p g).length ≤ 75 := by
  cases g <;> simp only [single,ch_size,ct_size,toff_size] <;> decide

theorem size (gs : List (Gate n)) : (compile p gs).length ≤ 75*gs.length := by
  induction gs with
  | nil => simp [compile]
  | cons g gs ih =>
    rw [show compile p (g::gs) = single p g ++ compile p gs from rfl, List.length_append,
      List.length_cons,Nat.mul_succ]
    have := one_length p g
    omega

theorem one_run (g : Gate n) (x y : State N) (hy : y p.temp = false) :
    run (single p g) x y =
      if y p.flag then (g.relocate p.data).matrix x y else (1 : Sq (State N)) x y := by
  rw [←List.append_nil (single p g)]
  cases g with
  | H i => rw [single,ch_run,run_single,run];rfl
  | T i =>
    rw [single,ct_run _ _ _ _ _ _ hy,Gate.relocate,Gate.matrix,run]
    cases y p.flag
    · simp [code]
    · cases hy' : y (p.data i) <;> by_cases he : x = y <;>
        simp [he,code,Matrix.one_apply,hy']
  | CNOT i j h =>
    rw [single,toff_run,run,Gate.relocate,Gate.matrix]
    cases y p.flag <;> simp [Matrix.one_apply]

variable {f : Bool → State n → State N}

structure Uses (p : Site n N) (f : Bool → State n → State N) : Prop where
  data : ∀ c, OnWires p.data (f c)
  flag : ∀ c y, f c y p.flag = c
  temp : ∀ c y, f c y p.temp = false

theorem on_flag (h : Uses p f) (g : Gate n) (c : Bool) :
    run (single p g) * move (f c) =
    move (f c) * (if c then g.matrix else (1 : Sq (State n))) := by
  cases c
  · rw [if_neg Bool.false_ne_true,Matrix.mul_one]
    ext x y
    rw [move_col,one_run _ _ _ _ (h.temp _ _),h.flag]
    simp [Matrix.one_apply,move]
  · rw [if_pos rfl,← (h.data true).one]
    ext x y
    rw [move_col,one_run _ _ _ _ (h.temp _ _),h.flag,move_col]
    rfl

theorem on_branch (h : Uses p f) (gs : List (Gate n)) (c : Bool) :
    run (compile p gs) * move (f c) = move (f c) * (if c then run gs else 1) := by
  induction gs with
  | nil => simp [compile,run]
  | cons g gs ih =>
    rw [show compile p (g::gs) = single p g ++ compile p gs from rfl,
      run_append,Matrix.mul_assoc,on_flag p h,←Matrix.mul_assoc,ih]
    cases c <;> simp [run,Matrix.mul_assoc]

theorem compiled (h : Uses p f) (gs : List (Gate n)) :
    run (compile p gs) * move (Function.uncurry f) =
    move (Function.uncurry f) * ctrl (run gs) := by
  ext i ⟨b,x⟩
  have hh := congrArg (fun M => M i x) (on_branch p h gs b)
  dsimp only at hh
  rw [move_col] at hh ⊢
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ctrl, branches_apply, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases b <;> simpa [Matrix.mul_apply, Function.uncurry, move,ite_mul] using hh

end Control
end UnitaryQFT.Preprocessing.Listing
