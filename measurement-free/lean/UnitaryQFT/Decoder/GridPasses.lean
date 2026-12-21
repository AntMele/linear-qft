import UnitaryQFT.Decoder.GridForward
import UnitaryQFT.Decoder.GridTerminal
import UnitaryQFT.Decoder.VoteBudget

/-! Composition and cost of the decoder of Appendix F. Each forward
step runs once. During reconstruction a level v may be revisited from
each of the v preceding levels, including v itself. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u t K : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

/-- The backward circuit updates the compressed error records on the
common success event. It has a worst-case gate bound on every input. -/
def Backward (P : Partitions I) (t K : ℕ) :=
  ∀ u < t, ∃ f : Banks P (u+2) × Banks P (u+1) → Banks P (u+1),
    Computes f (∑ v ∈ Icc (u+1) t, K * price I v) ∧
    ∀ E, P.bad E t = ∅ →
      f (restored P t (u+1) (P.residual E (u+1)),
        record P (u+1) (P.toRecords (u+1) (P.checks (P.residual E u) (u+1)))) =
        restored P t u (P.residual E u)

def downCost (I : Type) [Fintype I] (t K i : ℕ) :=
  (∑ v ∈ Icc i t, K * price I v) + 10 * price I i

def down (u : ℕ) (f : Banks P (u+2) × Banks P (u+1) → Banks P (u+1))
    (z : Returned P (u+1) × Banks P (u+1)) :=
  finish P u (f (z.1.1,z.2))

theorem down_cost {f : Banks P (u+2) × Banks P (u+1) → Banks P (u+1)}
    (hf : Computes f (∑ v ∈ Icc (u+1) t, K * price I v)) :
    Computes (down u f) (downCost I t K (u+1)) :=
  (hf.pre (projPair (Projection.fst.comp Projection.fst) Projection.snd)).seq (finish_cost P u)

def total (I : Type) [Fintype I] (K t : ℕ) :=
  ∑ i ∈ Icc 1 t, (12000000 * price I i + downCost I t K i)

theorem passes (D : P.Refinement)
    (hg : ∀ u ≤ t, ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u))
    (back : Backward P t K) :
    ∃ F : P.Passes t, ∑ i ∈ Icc 1 t, F.cost i = total I K t := by
  let f (u : ℕ) : Banks P (u+2) × Banks P (u+1) → Banks P (u+1) :=
    if h : u < t then (back u h).choose else fun _ => zeros _
  have f_cost (u : ℕ) (h : u < t) :
      Computes (f u) (∑ v ∈ Icc (u+1) t, K * price I v) := by
    rw [show f u = _ from dif_pos h]
    exact (back u h).choose_spec.1
  refine ⟨{
    X := fun u => Banks P (u+1)
    Y := Returned P
    W := fun u => Banks P (u+1)
    start := Grid.start P
    stop := Prod.snd
    start_wire := start_proj P
    stop_wire := Projection.snd
    forward := advance D
    backward := fun i => down i (f i)
    a := fun i => 12000000 * price I i
    b := downCost I t K
    up := fun i h => advance_cost D i (hg _ h) (hs _ h)
    down := fun i h => down_cost (f_cost i h)
    state := fun i => Grid.state P (i+1)
    record := fun i => Grid.record P (i+1)
    restored := Grid.output P t
    initial := Grid.initial P
    terminal := fun _ h => Grid.terminal h
    output := fun E => by simp [Grid.output]
    next := fun i h => advance_eq D i (hs _ h)
    previous := ?_
  },rfl⟩
  intro i hi E he
  simp only [down,Grid.output,f,dif_pos hi]
  rw [(back i hi).choose_spec.2 E he]
  exact finish_eq D he i

theorem triangle (t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 t, ∑ v ∈ Icc i t, f v = ∑ v ∈ Icc 1 t, v * f v := by
  have hh (i : ℕ) (hi : i ∈ Icc 1 t) :
      ∑ v ∈ Icc i t, f v = ∑ v ∈ Icc 1 t, if i ≤ v then f v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp only [mem_Icc,mem_filter] at *
    omega
  rw [sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_filter,show ((Icc 1 t).filter fun i => i ≤ v) = Icc 1 v by
    ext i
    simp only [mem_Icc,mem_filter] at *
    omega]
  rw [sum_const,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel]

def coefficient (K : ℕ) := decoder_sum.choose * (12000010 + K)

theorem total_le (I : Type) [Fintype I] (K t : ℕ) :
    total I K t ≤ coefficient K * Fintype.card I := by
  have he : total I K t =
      ∑ i ∈ Icc 1 t, (12000000 * price I i + (i*(K*price I i) + 10*price I i)) := by
    simp only [total,downCost,sum_add_distrib]
    rw [triangle t (fun i => K*price I i)]
  rw [he,coefficient,Nat.mul_assoc]
  apply decoder_sum.choose_spec
  intro i _
  have hh : price I i * 2^(8*(i/8)) ≤ Fintype.card I * (1+8*i)^3 := by
    unfold price rows bits
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  calc
    _ = (12000010+i*K) * (price I i * 2^(8*(i/8))) := by ring
    _ ≤ ((12000010+K)*(1+i))*(Fintype.card I * (1+8*i)^3) :=
      Nat.mul_le_mul (by nlinarith) hh
    _ = _ := by ring

theorem checks (D : P.Refinement)
    (hg : ∀ u ≤ t, ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u))
    (back : Backward P t K) :
    ∃ F : P.Passes t, ∑ i ∈ Icc 1 t, F.cost i ≤ coefficient K * Fintype.card I := by
  obtain ⟨F,hF⟩ := passes D hg hs back
  exact ⟨F,hF.le.trans (total_le _ _ _)⟩

end UnitaryQFT.Voting.Grid
