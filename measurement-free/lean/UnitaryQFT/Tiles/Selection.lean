import UnitaryQFT.Tiles.Tape

/-! On accepted inputs the coefficients are the exact products in the inverse series. Rejected inputs have zero amplitude regardless of any intermediate address. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

open Reciprocal
open Select (slots)
theorem reject (x : Tape K p q) (h : accepted m x ≠ true) :
    Crossing.trial m x = 0 := by
  by_cases hx : x.1 = 0
  · rw [Crossing.trial,if_pos hx]
    split
    · rfl
    rename_i hy
    by_cases hd : degree x ≤ K
    · have he := mt (pass_iff (m:=m) x hx hy hd).mpr h
      change Crossing.piece m (degree x) _ = _
      rw [Crossing.piece,dif_pos hd]
      split
      · rename_i hv
        exact if_neg (fun hw => he ⟨hv,hw⟩)
      · rfl
    · exact dif_neg hd
  · exact False.elim (h (by simp [accepted,hx]))

theorem formula (x : Tape K p q) (h : accepted m x = true) :
    (∏ i, if (source x).1 i then Crossing.base ((source x).2 i) else 1) = Crossing.trial m x := by
  by_cases hx : x.1 = 0
  · have hy : x.2.1 ≠ 0 := by
      intro he;simp [accepted,hx,he] at h
    have hd : degree x ≤ K := by
      have hh := h
      simp only [accepted,hx,Slot.sorted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact (hh.resolve_left (by simp)).1.1.2.1
    obtain ⟨hv,ha⟩ := (pass_iff x hx hy hd).mp h
    rw [Crossing.trial,if_pos hx,if_neg hy]
    change _ = Crossing.piece m (degree x) _
    rw [Crossing.piece,dif_pos hd,if_pos hv,Crossing.sample,if_pos ha]
    simp only [source,hx,decide_true,Bool.true_and,decide_eq_true_eq]
    exact active_prod hd (fun i => Crossing.base (field x i))
  · simp [source,hx,Crossing.trial]

theorem evaluate (c : Compact.Machine) (x : Tape (slots p) p q) :
    (if accepted m x then factors c (source x) else 0) = Crossing.trial m x := by
  split
  · rename_i he
    rw [factors_eq c _ (covered x he),formula x he]
  · rename_i he
    exact (reject x he).symm

end Tiles

end UnitaryQFT.Preprocessing.Wired
