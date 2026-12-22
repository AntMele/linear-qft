import UnitaryQFT.Multiplicity.Validate

/-! Only the first k entries of the proposed multiplicity list are sampled when the total degree is k. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


open Sampling

def truncate (k : ℕ) (y : ListOf K p) (j : Fin K) := if j.val < k then y j else 0
def correct (K : ℕ) (x : ListOf g p) (j : Fin K) : Word p := ↑(height (values x) j.val)

theorem correct_val (hg : g < 2^p) (x : ListOf g p) (j : Fin K) :
    values (correct K x) j = height (values x) j.val :=
  ZMod.val_natCast_of_lt (lt_of_le_of_lt (height_le _ _) hg)

theorem correct_total (hg : g < 2^p) {x : ListOf g p} (h : degree x ≤ K) :
    degree (correct K x) = degree x := by
  unfold degree
  simp only [correct_val hg]
  exact total h

theorem correct_zero (x : ListOf g p) (j : Fin K) (hj : degree x ≤ j.val) :
    correct K x j = 0 := by
  have he (i : Fin g) : ¬ j.val < values x i :=
    not_lt.mpr ((entry_le (values x) i).trans hj)
  simp [correct,height,he]

theorem draw_iff (hd : g = 2^d) (hq : K ≤ 2^q) (hg : g < 2^p)
    {x : ListOf g p} (h : degree x ≤ K) (y : ListOf K p) :
    valid hd q (x,truncate (degree x) y) = true ↔ front h y = front h (correct K x) := by
  rw [valid_iff hd hq h]
  constructor
  · intro ht
    funext j
    apply ZMod.val_injective
    have hu := (ht (j.castLE h)).trans (correct_val hg x (j.castLE h)).symm
    simpa only [front,values,truncate,if_pos (show (j.castLE h).val < degree x from j.isLt)] using hu
  · intro he j
    rw [←correct_val hg x j]
    change (truncate (degree x) y j).val = (correct K x j).val
    by_cases hj : j.val < degree x
    · rw [truncate,if_pos hj]
      exact congrArg ZMod.val (congrFun he ⟨j.val,hj⟩)
    · rw [truncate,if_neg hj,correct_zero x j (not_lt.mp hj)]

theorem draw_avg (hd : g = 2^d) (hq : K ≤ 2^q) (hg : g < 2^p)
    {x : ListOf g p} (h : degree x ≤ K) (f : ListOf K p → ℂ) :
    avg (fun y : ListOf K p =>
      if valid hd q (x,truncate (degree x) y) then f (truncate (degree x) y) else 0) =
        f (correct K x) / 2^(p*degree x) := by
  let t (a : ListOf (degree x) p) := if a = front h (correct K x) then f (correct K x) else 0
  calc
    _ = avg (fun y => t (front h y)) := by
      apply congrArg avg
      funext y
      unfold t
      split
      · rename_i hv
        rw [if_pos ((draw_iff hd hq hg h y).mp hv)]
        congr 1
        funext j
        apply ZMod.val_injective
        exact ((valid_iff hd hq h).mp hv j).trans (correct_val hg x j).symm
      · rename_i hv
        rw [if_neg (mt (draw_iff hd hq hg h y).mpr hv)]
    _ = _ := by
      rw [average_front h t]
      simp [avg,t,ListOf,Word,ZMod.card,pow_mul]

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
