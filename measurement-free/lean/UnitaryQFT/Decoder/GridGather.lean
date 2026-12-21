import UnitaryQFT.Decoder.GridLookup

/-! Gathering the comparison bits by source bucket. A row is identified
by its array and its row address, so the gathering map is fixed before
the records are supplied. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset
open Encoding hiding Bits
open scoped Classical

variable {J K : Type} [DecidableEq J] [DecidableEq K] [Fintype J] [Fintype K]

def gather (e : J → K) (S : Finset J) (z : J → Bool) (k : K) :=
  decide (∃ j ∈ S, e j = k ∧ z j = true)

theorem gather_cost (e : J → K) (S : Finset J) :
    Computes (gather e S) (S.card*66) := by
  induction S using Finset.induction_on with
  | empty => simpa [gather] using
      (Computes.proj (Projection.const (A:=J → Bool) (fun _ : K => false)))
  | @insert j S hj ih =>
    let T := (J → Bool) × (K → Bool)
    let step (z : T) := !(!z.1 j && !z.2 (e j))
    have hc : Computes step 66 := by
      have hl := Computes.proj ((Sort.get_proj j).comp
        (Projection.fst (A:=J → Bool) (B:=K → Bool)))
      have hr := Computes.proj ((Sort.get_proj (e j)).comp
        (Projection.snd (A:=J → Bool) (B:=K → Bool)))
      exact (hl.negate.conjunction hr.negate).negate
    let write (z : (K → Bool) × Bool) (k : K) := if e j = k then z.2 else z.1 k
    have hw : Projection write := by
      rintro ⟨k,b⟩
      by_cases h : e j = k
      · exact .inr ⟨Sum.inr b,fun z => by simp [write,h]⟩
      · exact .inr ⟨Sum.inl (k,b),fun z => by simp [write,h]⟩
    rw [card_insert_of_notMem hj,Nat.succ_mul]
    have ha := ((Computes.proj (Projection.self _)).pair ih).seq
      (((Computes.proj Projection.snd).pair hc).map hw)
    convert ha.mono (show _ ≤ S.card*66+66 by omega) using 1
    funext z k
    apply Bool.eq_iff_iff.mpr
    by_cases h : e j = k <;> simp [gather,step,write,h]

variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color} {h : c ≠ d}

def proposed (P : Partitions I) (u : ℕ) (c : Color) (z : Bank P u c) (i : I) :=
  accepts (z (P.groupOf u c i)) (P.addr u c i)

def agreement (P : Partitions I) (u : ℕ) (c d : Color)
    (z : Bank P u c × Bank P u d) (r : P.Layers u c) :=
  decide (∃ i : I, P.groupOf u c i = r ∧ proposed P u c z.1 i ∧ proposed P u d z.2 i)

namespace Layout
variable (G : Layout P u h)

def source (j : G.Row) := P.groupOf u c (G.entry (j.1,j.2,0))

theorem source_eq (l : G.Index) (b a : Lane u) :
    G.source (l,b) = P.groupOf u c (G.entry (l,b,a)) :=
  (G.row _ _ _ _ _).mpr rfl

theorem gather_eq (z : Bank P u c × Bank P u d) :
    gather G.source univ (G.matchRows z) = agreement P u c d z := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [gather,agreement,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,b⟩,_,hr,hm⟩
    obtain ⟨a,hs,hd⟩ := (G.matchRows_eq z l b).mp hm
    exact ⟨G.entry (l,b,a),(G.source_eq l b a).symm.trans hr,hs,hd⟩
  · rintro ⟨i,hr,hs,hd⟩
    obtain ⟨⟨l,b,a⟩,rfl⟩ := G.entry.surjective i
    exact ⟨(l,b),mem_univ _,(G.source_eq l b a).trans hr,
      (G.matchRows_eq z l b).mpr ⟨a,hs,hd⟩⟩

theorem agreement_cost :
    Computes (agreement P u c d) (Fintype.card G.Row * (32000 * (1+8*u)^3)) := by
  have hc := G.matchRows_cost.seq (gather_cost G.source univ)
  simp only [gather_eq,card_univ] at hc
  apply hc.mono
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have : 0 < (1+8*u)^3 := by positivity
  omega

end Layout
end UnitaryQFT.Voting.Grid
