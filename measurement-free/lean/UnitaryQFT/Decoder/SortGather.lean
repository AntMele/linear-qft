import UnitaryQFT.Decoder.SortArray

/-! Gathering the array headers by destination bucket. The wiring
is independent of the addresses that the buckets propose. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset
open Encoding hiding Bits
open scoped Classical

variable {J K A : Type} [DecidableEq J] [DecidableEq K] [Fintype J] [Fintype K]
    [AddCommMonoid A] [Reg A]

def groupSum (e : J → K) (S : Finset J) (z : J → A) (k : K) :=
  ∑ j ∈ S, if e j = k then z j else 0

theorem groupSum_cost {g : ℕ} (hadd : Computes (fun z : A × A => z.1+z.2) g)
    (e : J → K) (S : Finset J) :
    Computes (groupSum (A:=A) e S) (S.card*g) := by
  induction S using Finset.induction_on with
  | empty => simpa [groupSum] using
      (Computes.proj (Projection.const (A:=J → A) (fun _ : K => (0:A))))
  | @insert j S hj ih =>
    let T := (J → A) × (K → A)
    let step (z : T) := z.1 j + z.2 (e j)
    have hc : Computes step g :=
      hadd.pre (projPair ((Sort.get_proj j).comp Projection.fst)
        ((Sort.get_proj (e j)).comp Projection.snd))
    let write (z : (K → A) × A) (k : K) := if e j = k then z.2 else z.1 k
    have hw : Projection write := by
      rintro ⟨k,b⟩
      by_cases h : e j = k
      · exact .inr ⟨Sum.inr b,fun z => by simp [write,h]⟩
      · exact .inr ⟨Sum.inl (k,b),fun z => by simp [write,h]⟩
    rw [card_insert_of_notMem hj,Nat.succ_mul]
    have ha := ((Computes.proj (Projection.self _)).pair ih).seq
      (((Computes.proj Projection.snd).pair hc).map hw)
    convert ha.mono (show _ ≤ S.card*g+g by omega) using 1
    funext z k
    by_cases h : e j = k <;> simp [groupSum,step,write,h,hj]

variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color} {h : c ≠ d}

def summary (P : Partitions I) (u : ℕ) (c d : Color)
    (x : Bank P u c) (k : P.Layers u d) : Summary u :=
  ∑ i, if P.groupOf u d i = k ∧ proposed P u c x i then (1,P.addr u d i) else 0

namespace Layout
variable (G : Layout P u h)

def destination (j : G.Row) := P.groupOf u d (G.entry (j.1,0,j.2))

theorem groupSum_eq (x : Bank P u c) :
    groupSum G.destination univ (G.sums x) = summary P u c d x := by
  funext k
  rw [groupSum,summary,← Equiv.sum_comp G.entry,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)]
  refine sum_congr rfl fun a _ => ?_
  rw [G.sums_eq,ite_sum_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [destination,(G.column l 0 a b a).mpr rfl]
  split_ifs <;> first | rfl | tauto

theorem summary_cost :
    Computes (summary P u c d) (Fintype.card G.Row * (64000 * (1+8*u)^3)) := by
  have hc := G.sums_cost.seq (groupSum_cost (Sort.total_add (8*u) (8*u)) G.destination univ)
  simp only [groupSum_eq,card_univ] at hc
  apply hc.mono
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  unfold addBudget
  omega

end Layout

theorem in_bucket {k : P.Layers u d} {i : I} :
    P.groupOf u d i = k ↔ i ∈ k.val := by
  constructor
  · intro he
    rw [← he]
    exact P.mem _ _ _
  intro hi
  obtain ⟨j,_,hj⟩ := mem_image.mp k.property
  exact Subtype.ext ((P.same u d j i (hj.symm ▸ hi)).trans hj)

def marks (P : Partitions I) (u : ℕ) (c d : Color)
    (x : Bank P u c) (k : P.Layers u d) := k.val.filter (proposed P u c x)

theorem summary_eq (x : Bank P u c) (k : P.Layers u d) :
    (summary P u c d x k).1.val = (marks P u c d x k).card ∧
    (summary P u c d x k).2 = ∑ i ∈ marks P u c d x k, P.addr u d i := by
  have he : summary P u c d x k =
      ∑ i ∈ marks P u c d x k, ((1 : Word (8*u+1)),P.addr u d i) := by
    have hs : marks P u c d x k =
        univ.filter (fun i => P.groupOf u d i = k ∧ proposed P u c x i) := by
      ext i
      simp only [marks,mem_filter,mem_univ,true_and,in_bucket]
    rw [hs,sum_filter]
    rfl
  have hcard : (marks P u c d x k).card < 2^(8*u+1) := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    obtain ⟨j,_,hj⟩ := mem_image.mp k.property
    rw [← hj]
    exact lt_of_le_of_lt (P.size u d j) (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [he,Prod.fst_sum,Prod.snd_sum,sum_const,nsmul_eq_mul,mul_one,ZMod.val_natCast,
    Nat.mod_eq_of_lt hcard]
  exact ⟨rfl,rfl⟩

end UnitaryQFT.Voting.Grid
