import HexagonV2.Switch.Depth

/-!
# Moving the repeated control and the data to their physical wires
-/

noncomputable section
namespace HexagonV2.Switch
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Schedule
open scoped Matrix.Norms.L2Operator
variable {A B C I : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] {c n N a d g k q : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def banks (n : ℕ) : Triple n ≃ State (Total n) where
  toFun z i := Sum.elim z.1 (Sum.elim z.2.1 z.2.2) ((slots n).symm i)
  invFun x := (fun i => x (slots n (.inl i)),fun i => x (slots n (.inr (.inl i))),
    fun i => x (slots n (.inr (.inr i))))
  left_inv z := by simp
  right_inv x := by
    funext j
    obtain ⟨i,rfl⟩ := (slots n).surjective j
    rcases i with i|(i|i) <;> simp

theorem banks_layout (n : ℕ) : Wiring (banks n) := by
  rintro ⟨j,w⟩
  obtain ⟨i,rfl⟩ := (slots n).surjective j
  rcases i with i|(i|i)
  · refine ⟨Sum.inl (i,w),fun x => ?_⟩
    change banks n x _ = x.1 i
    simp [banks]
  · refine ⟨Sum.inr (.inl (i,w)),fun x => ?_⟩
    change banks n x _ = x.2.1 i
    simp [banks]
  · refine ⟨Sum.inr (.inr (i,w)),fun x => ?_⟩
    change banks n x _ = x.2.2 i
    simp [banks]

def copies (n : ℕ) (b : Bool) : State n := fun _ => b
def loaded (b : Bool) (x : State n) := banks n (x,copies n b,zeros (State n))

theorem pins_work (i : Fin n) : Control.Uses (pins i) loaded := by
  constructor
  · intro b
    constructor
    · intro x j
      simp [pins,loaded,banks]
    · intro x y j hj
      obtain ⟨p,rfl⟩ := (slots n).surjective j
      rcases p with p|p
      · exact False.elim (hj p rfl)
      · simp [loaded,banks]
  · intro b y; simp [pins,loaded,banks,copies]
  · intro b y; simp [pins,loaded,banks,zeros_array]

theorem on_flag (l : List (Gate n)) (b : Bool) :
    run (spread l) * move (loaded b) =
    move (loaded b) * (if b then run l else 1) := by
  induction l with
  | nil =>
    simp only [spread,List.flatMap_nil,run,ite_self]
    rw [Matrix.one_mul,Matrix.mul_one]
  | cons v l ih =>
    rw [show spread (v::l) = Control.single (pins (first v)) v ++ spread l from rfl,
      run_append,Matrix.mul_assoc,Control.on_flag _ (pins_work _),← Matrix.mul_assoc,ih]
    cases b <;> simp [run]
    rw [Matrix.mul_assoc]

theorem parallel_control (l : List (Gate n)) (x y : State n) (b : Bool) :
    run (spread l) (loaded b y) (loaded b x) =
    (if b then run l else 1) y x := by
  have he := congrArg (fun M => M (loaded b y) x) (on_flag l b)
  dsimp only at he
  rw [move_col, Matrix.mul_apply] at he
  simpa only [Matrix.mul_apply,move,of_apply,loaded,Equiv.apply_eq_iff_eq,
    Prod.mk.injEq,and_true,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,if_true,one_mul] using he

end HexagonV2.Switch
