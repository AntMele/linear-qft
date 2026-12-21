import UnitaryQFT.Decoder.GridGather
import UnitaryQFT.Decoder.SortTotals

/-! Appendix F. For each column of a two-color array, count the valid
row proposals and XOR their addresses in the destination bucket.
The count has room for a full bucket, including all its other arrays. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color} {h : c ≠ d}

abbrev Summary (u : ℕ) := Sort.Total (8*u) (8*u)

def unpack (x : Full u) : Sort.Address (8*u) :=
  fun i => (bitsEquiv 1).symm fun _ => x i

theorem unpack_proj (u : ℕ) : Projection (unpack (u:=u)) :=
  fun p => .inr ⟨(p.1,()),fun x =>
    congrFun ((bitsEquiv 1).apply_symm_apply (fun _ => x p.1)) p.2⟩

theorem unpack_packed (x : AddressBits u) : unpack (packed x) = x := by
  have hh (a : ZMod 2) : (bitsEquiv 1).symm (fun _ => Locate.toBit a) = a := by
    apply (bitsEquiv 1).injective
    rw [Equiv.apply_symm_apply]
    funext j
    fin_cases a <;> fin_cases j <;> rfl
  exact funext fun i => hh (x i)

theorem packed_unpack (x : Full u) : packed (unpack x) = x := by
  have hh (a : Bool) : Locate.toBit ((bitsEquiv 1).symm (fun _ => a)) = a := by
    change _ = (fun _ : Fin 1 => a) 0
    rw [← Equiv.apply_symm_apply (bitsEquiv 1) (fun _ => a)]
    generalize (bitsEquiv 1).symm (fun _ => a) = v
    rw [Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  exact funext fun i => hh (x i)

def place (r : Fin 8) (b : Lane u) (z : Bool × Full u) : Summary u :=
  if z.1 then (1,unpack (translate r z.2 (packed b))) else 0

theorem place_cost (r : Fin 8) (b : Lane u) :
    Computes (place (u:=u) r b) (500*(1+8*u)) := by
  have ha := ((translate_cost (u:=u) r).pre
    (projPair (Projection.snd (A:=Bool)) (Projection.const (packed b)))).map (unpack_proj u)
  have hc : Projection (fun z : Bool × Sort.Address (8*u) =>
      ((1 : Word (8*u+1)),z.2)) := projPair (Projection.const _) Projection.snd
  refine (((Computes.proj Projection.fst).pair ha).seq
    (Sort.choose_cost Projection.fst hc (Projection.const 0))).mono ?_
  simp only [Sort.Address,width_prod,width_word,width_array,Fintype.card_fin]
  omega

namespace Layout
variable (G : Layout P u h)

def item (x : Bank P u c) (l : G.Index) (b : Lane u) : Word (bits u) × Summary u :=
  let a := G.requests x l b
  (a,place (slot h.symm) b ((G.extract x (l,b)).1,
    (G.header (zeros (Bank P u d)) l a).2))

theorem item_cost :
    Computes G.item (Fintype.card G.Row * (31000 * (1+8*u)^3)) := by
  have hin := G.extract_cost.map (projPair (Projection.self _)
    (Projection.const (zeros (Bank P u d))))
  let T := G.Data × (G.Index → Lane u → Header u)
  let f (z : T) (j : G.Row) :=
    (toWord (u:=u) (z.1.1 j).2, place (slot h.symm) j.2 ((z.1.1 j).1,(z.2 j.1 j.2).2))
  have hf (j : G.Row) : Computes (fun z => f z j) (500*(1+8*u)) := by
    have hl : Projection (fun z : T => z.1.1 j) :=
      (Sort.get_proj j).comp (Projection.fst.comp Projection.fst)
    have hr : Projection (fun z : T => (z.2 j.1 j.2).2) :=
      Projection.snd.comp ((Sort.get_proj j.2).comp ((Sort.get_proj j.1).comp Projection.snd))
    have hc := (place_cost (slot h.symm) j.2).pre (projPair (Projection.fst.comp hl) hr)
    exact ((Computes.proj ((toWord_proj u).comp (Projection.snd.comp hl))).pair hc).mono (by omega)
  have hj := (Computes.proj (Projection.self G.Data)).pair G.route_cost
  have hm : Projection (fun z : G.Row → Word (bits u) × Summary u =>
      fun (l : G.Index) (b : Lane u) => z (l,b)) :=
    fun p => .inr ⟨(⟨p.1,p.2.1⟩,p.2.2),fun _ => rfl⟩
  apply (((hin.seq hj).seq (Computes.assemble (f:=f) hf)).map hm).mono
  simp only [Nat.zero_add,← Nat.mul_add,Row]
  apply Nat.mul_le_mul_left
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  omega

def sums (x : Bank P u c) (j : G.Row) :=
  Sort.collect (G.item x j.1) (colWord u j.2)

theorem sums_eq (x : Bank P u c) (l : G.Index) (a : Lane u) :
    G.sums x (l,a) = ∑ b, if proposed P u c x (G.entry (l,b,a)) then
      ((1 : Word (8*u+1)),P.addr u d (G.entry (l,b,a))) else 0 := by
  rw [sums,Sort.collect,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  have he : G.requests x l b = colWord u a ↔ (G.extract x (l,b)).2 = packed a :=
    (bitsEquiv (bits u)).symm.injective.eq_iff
  simp only [proposed,← G.extract_eq]
  simp only [item,accepts,place,he]
  by_cases ha : (G.extract x (l,b)).2 = packed a
  · simp only [ha,ite_true,and_true,header,he.mpr ha,Equiv.symm_apply_apply,
      G.replace_header,unpack_packed]
  simp [ha]

theorem sums_cost :
    Computes G.sums (Fintype.card G.Row * (63000 * (1+8*u)^3)) := by
  have hh (l : G.Index) := (Sort.collect_cost (Sort.total_add (8*u) (8*u))
    (show Fintype.card (Lane u) = 2^(bits u) from side u)).pre
      (Sort.get_proj (A:=Lane u → Word (bits u) × Summary u) l)
  have hc := Computes.assemble hh
  have hm : Projection (fun z : G.Index → Word (bits u) → Summary u =>
      fun j : G.Row => z j.1 (colWord u j.2)) :=
    fun p => .inr ⟨(p.1.1,colWord u p.1.2,p.2),fun _ => rfl⟩
  apply (G.item_cost.seq (hc.map hm)).mono
  have ht : bits u ≤ 8*u := by unfold bits; omega
  simp only [Row,Fintype.card_prod,side,Sort.Total,Sort.Address,width_prod,width_word,
    width_array,Fintype.card_fin,addBudget,pow_succ _ (bits u)]
  rw [show 8*(u/8) = bits u from rfl]
  generalize 2^(bits u) = n
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk]
  ring_nf
  gcongr <;> omega

end Layout
end UnitaryQFT.Voting.Grid
