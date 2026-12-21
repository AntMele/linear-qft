import UnitaryQFT.Decoder.GridMerge
import UnitaryQFT.Decoder.SortHistogram

/-! The forward step in Appendix F. Select records by majority,
subtract their syndrome by XOR, then combine the child buckets. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff

variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

def xorRec (z : Rec u × Rec u) : Rec u :=
  (z.1.1 ^^ z.2.1, xorBits z.1.2 z.2.2)

theorem xorRec_cost (u : ℕ) : Computes (xorRec (u:=u)) (5+8*u*5) := by
  let T := Rec u × Rec u
  have ha : Projection (fun z : T => z.1.1) := Projection.fst.comp Projection.fst
  have hb : Projection (fun z : T => z.2.1) := Projection.fst.comp Projection.snd
  have hx := Sparse.bit_xor (Computes.proj ha) (Computes.proj hb)
  have hy : Projection (fun z : T => (z.1.2,z.2.2)) :=
    projPair (Projection.snd.comp Projection.fst) (Projection.snd.comp Projection.snd)
  exact hx.pair (xor_cost.pre hy)

def xorBanks (z : Banks P u × Banks P u) : Banks P u :=
  fun j => xorRec (z.1 j,z.2 j)

theorem xorBanks_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (xorBanks (P:=P) (u:=u)) (45*price I u) := by
  have hh (j : Place P u) : Computes
      (fun z : Banks P u × Banks P u => xorBanks z j) (5+8*u*5) :=
    (xorRec_cost u).pre (projPair ((Sort.get_proj j).comp Projection.fst)
      ((Sort.get_proj j).comp Projection.snd))
  apply (Computes.assemble (f:=xorBanks) hh).mono
  have he : 5+8*u*5 ≤ (1+8*u)^3 * 5 := by
    have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
    omega
  exact (Nat.mul_le_mul (place_count hs) he).trans (by unfold price; exact le_of_eq (by ring))

theorem xorBanks_state (E F : Finset I) : xorBanks
    (state P u (P.checks E u),state P u (P.checks F u)) =
    state P u (P.checks (E ∆ F) u) := by
  funext j
  simp only [state,xorBanks,xorRec,checks_xor,Locate.bits,Prod.fst_add,Prod.snd_add,
    Locate.bit_add,Pi.add_apply]
  rfl

def advance (D : P.Refinement) (u : ℕ) (z : Banks P (u+1)) :=
  let w := decideBank 5 z
  (merge D u (xorBanks (z,update P (u+1) w)),w)

theorem advance_cost (D : P.Refinement) (u : ℕ)
    (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P (u+1) h))
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) :
    Computes (advance D u) (12000000*price I (u+1)) := by
  have h₀ := (Computes.proj (Projection.self _)).pair (decide_cost 5 hg hs)
  have h₁ := (Computes.proj (Projection.fst (A:=Banks P (u+1)))).pair
    ((update_cost hg hs).pre Projection.snd)
  have h₂ := (h₁.seq (xorBanks_cost hs)).seq (merge_cost D u hs)
  exact (h₀.seq (h₂.pair (Computes.proj Projection.snd))).mono (by omega)

theorem advance_eq (D : P.Refinement) (u : ℕ)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) (E : Finset I) :
    advance D u (state P (u+1) (P.checks (P.residual E u) (u+1))) =
      (state P (u+2) (P.checks (P.residual E (u+1)) (u+2)),
       record P (u+1) (P.toRecords (u+1) (P.checks (P.residual E u) (u+1)))) := by
  have hr : P.toRecords (u+1) (P.checks (P.residual E u) (u+1)) =
      P.store (u+1) (P.flips (u+1) (P.residual E u)) (P.voter (u+1) (P.residual E u)) := by
    simp only [toRecords,checks_report,flips,votes]
    rfl
  simp only [advance,records_eq hs,hr,update_eq (P.flips_fit _ _),xorBanks_state,merge_eq]
  rfl

end UnitaryQFT.Voting.Grid
