import UnitaryQFT.SeedMaker.Capacity

/-! Choose a fixed padding factor. The computed width is still linear in the seed width and leaves enough precision to test candidates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}


structure Family where
  data : Setup
  C : ℕ
  j : ℕ
  R : ℕ
  inner : Good C j
  smaller : ∀ b : ℕ, 1 ≤ b → ∃ X : Bootstrap.ProductList, X.Fits b C
  read : Lookup R

theorem family : Nonempty Family := by
  obtain ⟨z⟩ := setup_exists
  obtain ⟨C,j,hj,hC⟩ := smaller_seed
  obtain ⟨R,hR⟩ := lookup_exists
  exact ⟨⟨z,C,j,R,hj,hC,hR⟩⟩

def accuracy (s : ℕ) := 4*s+4

namespace Family

variable (f : Family)

def extra := Nat.clog 2 (16*f.data.group^2)
def multiplier := 2^f.extra
def factor := ratio f.data f.C f.j (Small.rate f.R)+100
def budget := f.factor*f.multiplier

structure Valid (f : Family) (s w h n t m : ℕ) : Prop extends Width f.data w h n t m where
  source : 3 ≤ s
  scale : w = f.multiplier*s

theorem Valid.width {f : Family} (q : f.Valid s w h n t m) : s ≤ w :=
  q.scale.symm ▸ (Nat.le_mul_of_pos_left s (by unfold multiplier;positivity))

theorem Valid.accurate {f : Family} (q : f.Valid s w h n t m) :
    f.data.group^2*(accuracy s+7) ≤ w := by
  have ha := Nat.le_pow_clog (by decide : 1 < 2) (16*f.data.group^2)
  calc
    _ ≤ f.data.group^2*(16*s) := Nat.mul_le_mul_left _
      (by have := q.source;unfold accuracy;omega)
    _ = 16*f.data.group^2*s := by ring
    _ ≤ _ := (Nat.mul_le_mul_right s ha).trans_eq q.scale.symm

def padded (k : ℕ) := f.extra+k

theorem eventually_valid :
    ∀ᶠ k : ℕ in atTop,
      let t := f.padded k
      f.Valid (2^k) (2^t) (step f.data t) (parts f.data t) t (orderBits f.data t) := by
  have hh : Tendsto f.padded atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k f.extra) tendsto_id
  filter_upwards [hh.eventually (scheduled f.data),eventually_ge_atTop (2:ℕ)] with k h hk
  refine ⟨h,?_,pow_add ..⟩
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)

end Family

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
