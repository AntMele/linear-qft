import UnitaryQFT.Calibration.Circuit

/-! To make both axes exact the actual circuit needs two controls.
Each test is computed and uncomputed reversibly on the data. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT LinearQFT.Circuit Exact Finset Matrix Encoding Product Shifts
open scoped ComplexConjugate

variable {s n d g : ℕ}

theorem controlled_block {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {X : Sq A} (h : Compiles X g) : Compiles (ctrl X) (40*g+1) := by
  obtain ⟨w,hw,U,hu,rfl⟩ := h
  refine ⟨w,by omega,_,((ctrl_cost hu).view (Wiring.assoc Bool A (Word w))).mono
    (by omega) (by omega),?_⟩
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [read_block]
  change ctrl U (a,x,0) (b,y,0) = _
  cases a <;> cases b <;> simp [ctrl,branches_apply,read_block,Matrix.one_apply]

def testCost (s g : ℕ) := 40*g+570*s+582

theorem test_block {f : Shift s → ℂ} (h : Compiles (diagonal f) g)
    {p : Shift s → Word s} (hp : Projection p) :
    Compiles (diagonal (fun z => if p z = 0 then 1 else f z)) (testCost s g) := by
  have hc := computed_pull (((Computes.threshold s 1).pre hp).pair
    (Computes.proj (Projection.self _))) (controlled_block h)
  simp only [Shift,width_prod,width_word,width_bool] at hc
  refine Compiles.mono (X:=_) ?_ (show 40*g+1+3*(1+(s+s))+2*(282*s+289+0) ≤
    testCost s g by unfold testCost; omega)
  convert hc using 1
  unfold pull
  congr 1
  funext z
  by_cases hz : p z = 0 <;> simp [ctrl,branches_apply,Nat.one_le_iff_ne_zero,ZMod.val_eq_zero,hz]

theorem axes_block {A : Data s} (h : Compiles (matrix (value A d)) g) :
    Compiles (matrix (value (Seed.axisCell A d) d)) (testCost s (testCost s g)) := by
  have ht := test_block (test_block h Projection.snd) Projection.fst
  convert ht using 1
  unfold matrix
  congr 1
  funext z
  simp [value,Seed.axisCell_val,ite_or]

def iterations (s g : ℕ) : ℕ → ℕ
  | 0 => g
  | j+1 => 303*(2*iterations s g j+377*s+8+2)+300

theorem iter_block {A : Data s} (h : Compiles (matrix (value A d)) g) (j : ℕ) :
    Compiles (matrix (value (iterate A d j).1 (iterate A d j).2)) (iterations s g j) := by
  induction j with
  | zero => simpa only [iterate,cache_eq,iterations] using h
  | succ j ih => simpa only [iterate,iterations,cache_eq] using update_block ih

def cost (s g j : ℕ) := testCost s (testCost s (iterations s g j))

theorem finish_block (C p : ℕ) (gs : List (Gate n)) (j : ℕ)
    (h : 2*subword (Seed.exponent C) p ≤ n) :
    let R := Seed.finish C p gs j
    Compiles (matrix (value R.out.1 R.out.2))
      (cost (subword (Seed.exponent C) p) (gs.length+3*n) j) := by
  simp only [Seed.finish_out,Seed.generate_out,Seed.tabulate]
  exact axes_block (iter_block (raw_block h gs) j)

end UnitaryQFT.Preprocessing.Calibration
