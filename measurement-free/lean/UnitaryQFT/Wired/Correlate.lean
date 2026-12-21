import UnitaryQFT.Wired.Start

/-! The correlation uses one uniform word t. We apply the conjugate coefficient at (t,y), add x into t, apply the coefficient at (x+t,y) and undo the addition. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Exact
variable {s d g : ℕ} {c : Circuit (Shift s)}

def swapLastW (A B D : Type) [Reg A] [Reg B] [Reg D] :
    Pos ((A × B) × D) ≃ Pos ((A × D) × B) :=
  ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans
    (Equiv.sumAssoc _ _ _).symm

def bump (s : ℕ) : Circuit (Shift s × Word s) :=
  view (left (add s) (Word s)) (swapLastW (Word s) (Word s) (Word s))

theorem bump_size (s : ℕ) : Size (bump s) (78*s+1) :=
  ((add_size s).left _).view _

theorem bump_has (s : ℕ) : Has (bump s) (move fun z => (z.1,z.1.1+z.2)) := by
  let e : (Shift s × Word s) ≃ (Shift s × Word s) :=
    ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩
  refine (((add_has s).leftMove (Word s)).viewMove e
    (swapLastW (Word s) (Word s) (Word s)) ?_).changeMove ?_
  · rintro u ((i|i)|i) <;> rfl
  · intro z
    exact Prod.ext rfl (add_comm _ _)

def projectTY (s : ℕ) : Read (Shift s × Word s) (Shift s)
  | .inl i => .inr (.inr i)
  | .inr i => .inr (.inl (.inr i))

theorem projectTY_reads (s : ℕ) :
    Reads (projectTY s) (fun z => (z.2,z.1.2)) := by
  rintro z (i|i) <;> rfl

def correlate (c : Circuit (Shift s)) : Circuit (Shift s) :=
  let v := pullList (bothOrder s) (projectTY s) c
  mean s (seq (adj v) (around (bump s) v))

theorem correlate_size (h : Size c g) : Size (correlate c) (8*g+1417*s+8) := by
  have ht := pullList_size h (bothOrder s) (projectTY s)
  exact (mean_size (ht.adj.seq (around_size (bump_size s) ht))).mono (by omega)

theorem correlate_has {A : Table.Data s} (h : Has c (Calibration.matrix A)) :
    Has (correlate c) (Calibration.matrix (Calibration.corr A)) := by
  unfold Calibration.matrix at h
  have hv := pullList_diag h (bothOrder s) (projectTY_reads s)
  have he : Function.Injective (fun z : Shift s × Word s => (z.1,z.1.1+z.2)) := by
    rintro ⟨x,t⟩ ⟨y,u⟩ hxy
    simp at hxy
    obtain ⟨rfl,hx⟩ := hxy
    rw [add_left_cancel hx]
  have hc := hv.adj.seq (around_diag (bump_has s) hv he)
  rw [diagonal_conjTranspose,diagonal_mul_diagonal] at hc
  exact mean_has hc

def refineOnce (c : Circuit (Shift s)) := boost (bothOrder s) (correlate c)

theorem refine_size (h : Size c g) : Size (refineOnce c) (1300000*(g+s+1)) :=
  (boost_size (correlate_size h) (bothOrder s)).mono (by omega)

theorem refine_has {A : Data s} (h : Has c (Calibration.matrix (value A d))) :
    Has (refineOnce c) (Calibration.matrix (value (update A d) (nextDen s d))) := by
  have hc := boost_has (correlate_has h) (bothOrder s)
  simpa only [refineOnce,Calibration.matrix,value,update_correct,Table.update,
    Table.Counted.average,Table.Counted.read,Table.Counted.times,Table.Counted.reflect,
    Table.Counted.amplify,Calibration.corr] using hc

end UnitaryQFT.Preprocessing.Wired
