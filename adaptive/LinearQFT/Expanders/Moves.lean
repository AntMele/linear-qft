import LinearQFT.Expanders.Frequency

/-! A directed torus walk with two translations, four shears and two holding moves. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

inductive Move where
  | stay (bit : Bool)
  | shift (swap : Bool)
  | shear (swap large : Bool)
deriving DecidableEq, Fintype

@[simp] theorem move_card : Fintype.card Move = 8 := by decide

variable {p : ℕ}

def amount (large : Bool) : ℕ := if large then 6 else 3

def rise (x y : Word p) (b : Bool) : Word p := y + (amount b : Word p)*x

def step (p : ℕ) (a : Move) : Equiv.Perm (Point p) :=
  match a with
  | .stay _ => Equiv.refl _
  | .shift false =>
    ⟨fun z => (z.1,z.2+1),fun z => (z.1,z.2-1),by intro z; simp,by intro z; simp⟩
  | .shift true =>
    ⟨fun z => (z.1+1,z.2),fun z => (z.1-1,z.2),by intro z; simp,by intro z; simp⟩
  | .shear false b =>
    ⟨fun z => (z.1,rise z.1 z.2 b),fun z => (z.1,z.2-(amount b : Word p)*z.1),
      by intro z; simp [rise],by intro z; simp [rise]⟩
  | .shear true b =>
    ⟨fun z => (rise z.2 z.1 b,z.2),fun z => (z.1-(amount b : Word p)*z.2,z.2),
      by intro z; simp [rise],by intro z; simp [rise]⟩

def dual (p : ℕ) : Move → Equiv.Perm (Point p)
  | .shear b c => step p (.shear (!b) c)
  | _ => Equiv.refl _

def offset (w : Point p) : Move → ℂ
  | .shift false => χ w.2
  | .shift true => χ w.1
  | _ => 1

@[simp] theorem offset_norm (w : Point p) (a : Move) : ‖offset w a‖ = 1 := by
  cases a with
  | shift b => cases b <;> simp [offset]
  | _ => simp [offset]

def wave (x w : Point p) := χ (x.1*w.1+x.2*w.2)

theorem wave_step (x w : Point p) (a : Move) :
    wave (step p a x) w = offset w a * wave x (dual p a w) := by
  cases a with
  | stay b => simp [step,dual,offset]
  | shift b =>
    cases b <;> simp only [wave,offset,step,dual,Equiv.coe_fn_mk,Equiv.refl_apply,← χ_add]
      <;> congr 1 <;> ring
  | shear b c =>
    cases b <;> simp only [wave,offset,step,dual,Bool.not_false,Bool.not_true,Equiv.coe_fn_mk,
      one_mul,rise] <;> congr 1 <;> ring

def diff (f : Ket (Point p)) (w : Point p) (a : Move) : ℝ :=
  ‖f w - offset w a * f (dual p a w)‖^2

theorem diff_nn (f : Ket (Point p)) (w : Point p) (a : Move) : 0 ≤ diff f w a :=
  sq_nonneg _

end LinearQFT.Expanders
