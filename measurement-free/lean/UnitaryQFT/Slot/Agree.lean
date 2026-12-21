import UnitaryQFT.Slot.Evaluate

/-! The table and the prefix are used only after the length tests have passed. On every other input both specifications give zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


noncomputable def limited (t : Digits.Data) (s : ℕ) (j : Choices k p) (n : ℕ)
    (u : Positions K p) (v : Sampling.Test (Sampling.reserve p)) :=
  if hn : n ≤ K then Sampling.sample t s j (front hn u) v else 0

variable {f : Reader K p}

theorem agrees (hf : Correct t s f) (hb : Budget p K) (z : Query K p)
    (h : z.1.1.val+1 ≤ K) (hn : z.2.1.val = required z.1)
    (v : Sampling.Test (Sampling.reserve p)) :
    Series.flagAmp (report ((true,true),result f (z,v))) =
      limited t s (front h z.1.2) z.2.1.val z.2.2 v := by
  simp only [result,report_true,Bool.true_and,valid,limited]
  by_cases hu : z.2.1.val ≤ K
  · rw [dif_pos hu,Sampling.sample,phase_eq z.2 hu]
    have he : z.1.1.val+1 ≤ z.2.1.val := by
      rw [hn,required_eq z.1 h]
      exact Nat.le_add_right _ _
    have hl := hu.trans hb.limit
    by_cases hw : positions z.2 ≤ 2^p
    · have hq : required z.1 ≤ 2^p := hn ▸ hl
      classical
      refine if_congr ?_ rfl rfl
      simp only [Bool.and_eq_true,decide_eq_true_eq,hu,hw,
        hits_iff hf z h hu hq hw,probe_iff z hb hu he hw,Sampling.accepts,←positions_eq z.2 hu,
        true_and]
    · simp [Sampling.accepts,←positions_eq z.2 hu,hw]
  · simp [hu]

open scoped Classical

theorem label_ok (hf : Correct t s f) (hb : Budget p K) (m : ℕ) (z : Sampling.Draw K p) :
    Series.flagAmp (label m f z) = trial t s m z := by
  rcases z with ⟨a,b,i,j,u,v⟩
  let x : Pick K p := (b,j)
  let y : Query K p := (x,↑(required x),u)
  have he : y.2.1.val = required x := by
    change (↑(required x):Count p).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (required_fits hb.limit x)]
  change Series.flagAmp (report ((decide (a=0),sorted m (b,i)),result f (y,v))) =
    if a = 0 then givenOrder t s m (b.val+1) (i,j,u,v) else 1
  by_cases ha : a = 0
  · rw [if_pos ha,decide_eq_true ha,givenOrder]
    by_cases hk : b.val+1 ≤ K
    · rw [dif_pos hk]
      by_cases hl : validIndices m (front hk i)
      · rw [if_pos hl,(sorted_iff (m:=m) (b,i) hk).mpr hl,agrees hf hb y hk he v,he,
          required_eq x hk]
        rfl
      · have hs : sorted m (b,i) = false :=
          Bool.eq_false_iff.mpr (mt (sorted_iff _ hk).mp hl)
        simp [hl,hs,report,Series.flag_eq]
    · simp [hk,sorted,show ¬b.val < K from hk,report,Series.flag_eq]
  · simp [ha,report,Series.flag_eq]

end Slot

end UnitaryQFT.Preprocessing.Wired
