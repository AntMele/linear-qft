import LinearQFT.Expanders.Walk
import LinearQFT.BitCode.Binary

/-! Each fixed walk acts by two affine forms. The coefficients do not depend on the input width. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

open Expanders

structure Form where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Form

def eval (L : Form) (x y : ℕ) := L.a*x + L.b*y + L.c

def shift (L : Form) : Form := ⟨L.a,L.b,L.c+1⟩
def plus (L M : Form) (t : ℕ) : Form := ⟨L.a+t*M.a,L.b+t*M.b,L.c+t*M.c⟩

@[simp] theorem eval_shift (L : Form) (x y : ℕ) :
    L.shift.eval x y = L.eval x y + 1 := by unfold shift eval; simp [add_assoc]

@[simp] theorem eval_plus (L M : Form) (t x y : ℕ) :
    (L.plus M t).eval x y = L.eval x y + t*M.eval x y := by
  simp only [plus,eval]; ring

end Form

namespace Affine

abbrev Pair := Form × Form

def alter (V : Pair) : Move → Pair
  | .stay _ => V
  | .shift false => (V.1,V.2.shift)
  | .shift true => (V.1.shift,V.2)
  | .shear false b => (V.1,V.2.plus V.1 (amount b))
  | .shear true b => (V.1.plus V.2 (amount b),V.2)

def run (p x y : ℕ) (V : Pair) : Point p := (V.1.eval x y,V.2.eval x y)

theorem alter_run (p x y : ℕ) (V : Pair) (a : Move) :
    run p x y (alter V a) = step p a (run p x y V) := by
  cases a with
  | stay _ => rfl
  | shift b => cases b <;> simp [alter,run,step]
  | shear b _ => cases b <;> simp [alter,run,step,rise]

def fold : {r : ℕ} → Expanders.Path r → Pair → Pair
  | 0,_,V => V
  | _+1,l,V => fold (fun i => l i.succ) (alter V (l 0))

theorem fold_run (p x y : ℕ) {r : ℕ} (l : Expanders.Path r) (V : Pair) :
    run p x y (fold l V) = walk p l (run p x y V) := by
  induction r generalizing V with
  | zero => rfl
  | succ r ih =>
    rw [fold,ih,alter_run,walk]
    rfl

def forms {r : ℕ} (l : Expanders.Path r) : Pair :=
  fold l (⟨1,0,0⟩,⟨0,1,0⟩)

theorem apply_forms (p x y : ℕ) {r : ℕ} (l : Expanders.Path r) :
    run p x y (forms l) = walk p l (x,y) := by
  rw [forms,fold_run]
  simp [run,Form.eval]

end Affine

end LinearQFT.BitCode
