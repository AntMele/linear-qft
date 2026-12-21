import UnitaryQFT.Decoder.GridRestore

/-! Reconstruction ends by expanding the first-scale records into
a single bit per position. On every other scale the output coordinates
are fixed zeros, which are projections and need no arithmetic. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u t : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

def readFlag (z : Banks P 1) (i : I) (c : Color) :=
  let v := z (home P 1 c i)
  v.1 && decide (v.2 = packed (P.addr 1 c i))

theorem readFlag_cost (P : Partitions I) (i : I) (c : Color) :
    Computes (fun z : Banks P 1 => readFlag z i c) (8*61+51) := by
  have hp := Sort.get_proj (A:=Rec 1) (home P 1 c i)
  have he := (compare_cost (n:=8)).pre (projPair (Projection.snd.comp hp)
    (Projection.const (packed (P.addr 1 c i))))
  exact ((Computes.proj (Projection.fst.comp hp)).conjunction he).mono (by omega)

def readout (z : Banks P 1) (i : I) := decide (∃ c, readFlag z i c = true)

theorem readout_cost (P : Partitions I) :
    Computes (readout (P:=P)) (Fintype.card I*6000) := by
  apply Computes.assemble
  intro i
  have hc := (Computes.every (f:=fun z : Banks P 1 => fun c => !(readFlag z i c))
    (fun c => (readFlag_cost P i c).negate)).negate
  rw [show Fintype.card Color = 9 by simp [Color]] at hc
  convert hc.mono (show _ ≤ 6000 by decide) using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [readout]

theorem readout_eq (z : P.Slots 1) : readout (record P 1 z) = indicator (P.expand 1 z) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [readout,indicator,decide_eq_true_eq,decide_eq_true_eq,expand,mem_filter]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro c
  rw [readFlag,Bool.and_eq_true,decide_eq_true_eq]
  exact names_record z c i

abbrev Returned (P : Partitions I) (u : ℕ) := Banks P (u+1) × (I → Bool)

def finish (P : Partitions I) : (u : ℕ) → Banks P (u+1) → Returned P u
  | 0, z => (z,readout z)
  | _+1, z => (z,zeros _)

def output (P : Partitions I) (t u : ℕ) (E : Finset I) : Returned P u :=
  (restored P t u E,if u = 0 then indicator E else zeros _)

theorem finish_cost (P : Partitions I) (u : ℕ) :
    Computes (finish P u) (10 * price I (u+1)) := by
  cases u with
  | zero =>
    apply ((Computes.proj (Projection.self _)).pair (readout_cost P)).mono
    simp [price,rows,bits]
    omega
  | succ u =>
    exact (Computes.proj (projPair (Projection.self _) (Projection.const (zeros _)))).mono
      (by omega)

theorem finish_eq (D : P.Refinement) {E : Finset I} (good : P.bad E t = ∅)
    (u : ℕ) : finish P u (restored P t u (P.residual E u)) =
      output P t u (P.residual E u) := by
  cases u with
  | zero =>
    rw [finish,output,if_pos rfl]
    refine Prod.ext rfl ?_
    change readout _ = _
    rw [restored,readout_eq]
    exact congrArg indicator (P.residual_store D good (Nat.zero_le _))
  | succ u =>
    rw [finish,output,if_neg (Nat.succ_ne_zero _)]

theorem output_empty (P : Partitions I) (t u : ℕ) : output P t u ∅ = zeros _ := by
  rw [output,zeros_prod]
  apply Prod.ext
  · funext j
    simp only [restored,record,store,zeros_array]
    simp
  · funext i
    simp [indicator,ite_apply]

theorem terminal {E : Finset I} (good : P.bad E t = ∅) :
    output P t t (P.residual E t) = zeros _ := by
  have he := P.residual_subset E t
  rw [good] at he
  rw [subset_empty.mp he,output_empty]

end UnitaryQFT.Voting.Grid
