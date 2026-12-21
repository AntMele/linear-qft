import UnitaryQFT.Calibration.Joint

/-! Appendix M. To evaluate A at z+x we apply Horner's rule to the
indeterminate x. One step multiplies a row by z+x and adds a constant.
We store every row before reading it twice in the next step. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

abbrev Row := ℕ → Gaussian

structure Saved where
  length : ℕ
  data : Vector Gaussian length

def atIndex (a : Saved) (j : ℕ) :=
  if hj : j < a.length then a.data[j]'hj else Gaussian.ofInt 0

instance : CoeFun Saved (fun _ => Row) := ⟨atIndex⟩

@[noinline] def write (n : ℕ) (f : Row) : Saved :=
  ⟨n,Vector.ofFn fun i => f i⟩

theorem read_lt (f : Row) {j : ℕ} (hj : j < n) :
    write n f j = f j := by simp [atIndex,write,hj]

theorem read_ge (f : Row) {j : ℕ} (hj : n ≤ j) :
    write n f j = Gaussian.ofInt 0 := by simp [atIndex,write,not_lt.mpr hj]

def update (u : ℤ) (z : Gaussian) (k n : ℕ) (f : Row) : Row
  | 0 => ((f 0).mul z).add ((Gaussian.ofInt u).scale (k*(n+1)))
  | j+1 => ((f (j+1)).mul z).add ((f j).scale k)

def rows (a : Poly s) (z : Gaussian) (k : ℕ) : ℕ → ℕ → Row
  | _,0 => fun _ => Gaussian.ofInt 0
  | i,n+1 => write (n+1) (update (a i) z k n (rows a z k (i+1) n))

noncomputable def coeff (a : Poly s) (z : Gaussian) (k d i n j : ℕ) : ℂ :=
  (rows a z k i n j).val (d+k*n)

theorem tail (a : Poly s) (z : Gaussian) (k d i n j : ℕ) (h : n ≤ j) :
    coeff a z k d i n j = 0 := by
  cases n with
  | zero => simp [coeff,rows,Gaussian.val_ofInt]
  | succ n => simp [coeff,rows,read_ge _ h,Gaussian.val_ofInt]

theorem constant (a : Poly s) (z : Gaussian) (k d i n : ℕ) :
    coeff a z k d i (n+1) 0 =
      coeff a z k d (i+1) n 0 * z.val k + a i / (2:ℂ)^d := by
  simp only [coeff,rows,read_lt _ (Nat.succ_pos n),update,
    Gaussian.val_add,Gaussian.val_scale,Gaussian.val_ofInt]
  rw [Nat.mul_succ,← Nat.add_assoc,Gaussian.val_mul]

theorem next (a : Poly s) (z : Gaussian) (k d i n j : ℕ) :
    coeff a z k d i (n+1) (j+1) =
      coeff a z k d (i+1) n (j+1) * z.val k + coeff a z k d (i+1) n j := by
  by_cases h : j < n
  · simp only [coeff,rows,read_lt _ (Nat.succ_lt_succ h),update,
      Gaussian.val_add,Nat.mul_succ,← Nat.add_assoc,Gaussian.val_scale,Gaussian.val_mul]
  · have hj : n ≤ j := le_of_not_gt h
    rw [tail _ _ _ _ _ _ _ (Nat.succ_le_succ hj),
      tail _ _ _ _ _ _ _ (hj.trans (Nat.le_succ _)),tail _ _ _ _ _ _ _ hj,zero_mul,zero_add]

end UnitaryQFT.Preprocessing.Calibration.Recenter
