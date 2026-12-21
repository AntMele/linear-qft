import UnitaryQFT.Product.MaskTail
import UnitaryQFT.Shifts.SeedMask

/-! Appendix G. Convert the spectral estimate for words to the
sign amplitudes used in the transcript formula. The planes in
the decoder are indexed from the least significant bit. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Seed
open scoped Real Classical

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def sparse (m : ℕ) (I : Type) [Fintype I] (t r : ℝ) :=
  univ.filter (fun x : Grid (2^m) I => (weight t x : ℝ) ≤ r)

theorem sparse_compl (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] (t r : ℝ) :
    univ \ sparse m I t r = heavy m I t r := by
  ext x
  simp [sparse,heavy]

def reversePlanes {X : Type} [Inhabited X] (a : Fin m → I → X) (i : I) (j : ℕ) :=
  if h : j < m then a (Fin.mk j h).rev i else default

def planes (x : Grid (2^m) I) : Planes I m := fun j i => bit (x i) j.val

variable (a : Fin m → I → ℝ) (e : Planes I m)

omit [DecidableEq I] in
theorem amplitude_eq (x : Grid (2^m) I) :
    amplitude a e (planes x) = signal (reversePlanes a) (reversePlanes e) x := by
  unfold amplitude signAmplitude signal wordPhase
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun j _ => ?_
  change signTerm (a j.rev i) (e j.rev i) (bit (x i) j.rev.val) = _
  simp only [reversePlanes,dif_pos j.isLt]
  cases bit (x i) j.rev.val <;> simp [signTerm,bitPhase]

omit [DecidableEq I] in
theorem signCount_eq :
    (signCount (reversePlanes e) m : ℝ) = Seed.weight e := by
  rw [signs_eq,Seed.weight,sum_comm (s:=univ) (t:=range m)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i, if reversePlanes e i j then (1:ℝ) else 0)]
  simp only [reversePlanes,dif_pos (Fin.isLt _)]
  exact Equiv.sum_comp Fin.revPerm (fun j => ∑ i, if e j i then (1:ℝ) else 0)

def planeSignal (x : Grid (2^m) I) := amplitude a e (planes x)

theorem plane_tail {N : ℕ} {t ρ A α : ℝ} (ht : 0 ≤ t)
    (hN : Fintype.card I*m = 2*N)
    (ha : ∀ j i, |a j i| ≤ A)
    (he : Seed.weight e ≤ α*N) (hsmall : 4*A^2 + α ≤ 3/8 * ρ*t^2) :
    ∑ x ∈ univ \ sparse m I t (ρ*N), ‖Product.coeff (planeSignal a e) x‖^2 ≤
      Real.exp (-(ρ*t^2/40)*N) := by
  rw [sparse_compl,show planeSignal a e = _ from funext (amplitude_eq a e)]
  refine spectral _ _ ht hN ?_ ((signCount_eq e).le.trans he) hsmall
  intro i j hj
  rw [reversePlanes,dif_pos hj]
  exact ha _ _

variable {R : Type} [Fintype R]

def left {X : Type} (a : Fin m → (I ⊕ R) → X) (j : Fin m) (i : I) := a j (.inl i)
def right {X : Type} (a : Fin m → (I ⊕ R) → X) (j : Fin m) (r : R) := a j (.inr r)

omit [DecidableEq I] in
theorem weight_left (z : Planes (I ⊕ R) m) : Seed.weight (left z) ≤ Seed.weight z := by
  rw [Seed.weight,Seed.weight]
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)

omit [DecidableEq I] in
theorem amplitude_split (a : Fin m → (I ⊕ R) → ℝ) (z : Planes (I ⊕ R) m)
    (x : Grid (2^m) I) (r : Planes R m) :
    amplitude a z (fun j => Sum.elim (planes x j) (r j)) =
      planeSignal (left a) (left z) x * amplitude (right a) (right z) r := by
  simp only [planeSignal,amplitude,signAmplitude,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,prod_mul_distrib,left,right]

omit [DecidableEq I] in
theorem amplitude_unit (x : Planes I m) : ‖amplitude a e x‖ = 1 := by
  rw [amplitude,norm_prod]
  refine prod_eq_one fun j _ => ?_
  rw [signAmplitude,norm_prod]
  refine prod_eq_one fun i _ => ?_
  cases e j i <;> cases x j i <;> simp [signTerm]

end UnitaryQFT.Product.Mask
