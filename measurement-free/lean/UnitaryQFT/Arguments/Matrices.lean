import UnitaryQFT.Arguments.Dimensions
import UnitaryQFT.Encoding.ExpandBatch

/-! The three matrices in the proof certify the output of one fixed algorithm. None of their entries are inputs to the circuit generator. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

open Encoder
variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {s l m : ℕ}

structure Matrices (r : Reader) (i : Index I) (α η : ℝ) where
  G : Matrix (Row r i.count) I ℤ
  H : Matrix (Row r i.count) I ℤ
  E : Matrix (Extra r i.count) (Row r i.count) ℤ
  A : Matrix (Range r i.count) (Domain r i.count) ℤ
  codes : Codes α (totalCap r) G H E
  dist : Distance η A
  common : (first r i).Prints (encoder G H) (totalCap r*i.count)
  extra : (second r i.count).Prints E (totalCap r*i.count)
  source : (cross r i.count).Prints A (cap r*(2*span r i.count))

theorem fixed :
    ∃ (r : Reader) (α η : ℝ), 0 < α ∧ 0 < η ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (i : Index I),
        0 < i.count → Nonempty (Matrices r i α η) := by
  obtain ⟨K⟩ := LinearQFT.Expanders.seed_exists
  refine ⟨standard K,rate K/2,rate K,half_pos (rate_pos K),rate_pos K,?_⟩
  intro I _ _ i hn
  let r := standard K
  obtain ⟨G,H,E,hc,hg,he⟩ := standard_works K i hn
  have hp : 0 < (columnOrder r i.count).count := by
    change 0 < 2*span r i.count
    unfold span
    omega
  obtain ⟨M,hm,hd⟩ := build_prints K (columnOrder r i.count) hp
  exact ⟨⟨G,H,E,M,hc,hd,hg,he,hm⟩⟩

namespace Matrices

variable (M : Matrices r i α η) (hn : 0 < i.count)
  {u : Circuit (Shift s)} {f : Pair s → ℂ}

noncomputable def C := allGroups M.A

noncomputable def P (r : Reader) {n : ℕ} (h : 0 < n) :=
  repeatRows (repeatNext (cycle r h))

theorem left_prints :
    (three (Index.fin _) (Index.fin _) (cross r i.count)).Prints M.C
      (48*span r i.count+3*(cap r*(2*span r i.count))+5*Encoder.output r (2*span r i.count)) :=
  three_prints (Index.fin _) (Index.fin _) M.source

omit [Fintype I] [DecidableEq I] in
theorem right_prints :
    (repeatNet (Index.fin _) (cycle r hn)).Prints (P r hn) (maskOrder r i.count).count :=
  repeat_prints (Index.fin _) _

theorem computes (hu : Has u (diagonal f)) (l : ℕ) :
    Has (compute r i hn s l u)
      (diagonal fun z => localProduct f (selected M.G M.H M.C (P r hn) M.E z)) :=
  phase_has i (rowsOf r _) (maskOrder r _) (Index.fin _) M.common M.left_prints
    (right_prints hn) M.extra hu l

include M in
theorem cost (hu : Size u (m*(s+1))) (l : ℕ) :
    Size (compute r i hn s l u) (phaseFactor r m*i.count*(s+1)) := by
  apply (phase_size i (rowsOf r _) (maskOrder r _) (Index.fin _) M.common M.left_prints
    (right_prints hn) M.extra hu l).mono
  unfold phaseFactor
  rw [show (27100+m)*84*totalCap r*i.count =
    (27100+m)*(84*(totalCap r*i.count)) by ring]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅,h₆⟩ := dimension_bound r hn
  simp only [maskOrder,tripled,Index.sum,Index.fin,Range]
  omega

end Matrices

end Arguments

end UnitaryQFT.Preprocessing.Wired
