import UnitaryQFT.Decoder.GridCircuit
import UnitaryQFT.Decoder.SortLookup

/-! Lookup by a row record in a partition of another color. The column
identifier is the actual bit string obtained by the row test. A sorted
scan routes the address of the header and its destination record back
to each requesting row, including when many rows request one column. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color} {h : c ≠ d}

abbrev bits (u : ℕ) := 8*(u/8)
abbrev Rec (u : ℕ) := Bool × Full u
abbrev Bank (P : Partitions I) (u : ℕ) (c : Color) := P.Layers u c → Rec u
abbrev Header (u : ℕ) := Rec u × Full u

def toWord (z : Short u) := (bitsEquiv (bits u)).symm z

theorem toWord_proj (u : ℕ) : Projection (toWord (u:=u)) :=
  fun i => .inr ⟨(i,()),fun z => congrFun ((bitsEquiv (bits u)).apply_symm_apply z) i⟩

def colWord (u : ℕ) : Lane u ≃ Word (bits u) :=
  Equiv.ofBijective (fun a => toWord (u:=u) (packed a))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b he
      have hh := (bitsEquiv (bits u)).symm.injective he
      exact funext fun i => Locate.bit_inj (congrFun hh i),
    by rw [side,card_word]⟩)

def arrived (r : Fin 8) (b : Lane u) (x : Bool × Header u) :=
  (x.1 && x.2.1.1) && decide (x.2.1.2 = translate (u:=u) r x.2.2 (packed b))

theorem arrived_cost (r : Fin 8) (b : Lane u) :
    Computes (arrived r (u:=u) b) (8*u*66+102) := by
  let X := Bool × Header u
  have ha : Projection (fun x : X => x.1) := Projection.fst
  have hb : Projection (fun x : X => x.2.1.1) :=
    Projection.fst.comp (Projection.fst.comp Projection.snd)
  have hc : Projection (fun x : X => x.2.1.2) :=
    Projection.snd.comp (Projection.fst.comp Projection.snd)
  have hd : Projection (fun x : X => x.2.2) := Projection.snd.comp Projection.snd
  have h₀ := (translate_cost (u:=u) r).pre (projPair hd (Projection.const (packed b)))
  have h₁ := ((Computes.proj hc).pair h₀).seq compare_cost
  exact (((Computes.proj ha).conjunction (Computes.proj hb)).conjunction h₁).mono (by omega)

namespace Layout
variable (G : Layout P u h)

abbrev Row := G.Index × Lane u

def header (y : Bank P u d) (l : G.Index) (a : Word (bits u)) : Header u :=
  let i := G.entry (l,0,(colWord u).symm a)
  (y (P.groupOf u d i),packed (P.addr u d i))

def requests (x : Bank P u c) (l : G.Index) (b : Lane u) :=
  toWord (u:=u) (G.extract x (l,b)).2

def matchRows (z : Bank P u c × Bank P u d) (r : G.Row) :=
  arrived (u:=u) (slot h.symm) r.2
    ((G.extract z.1 r).1,G.header z.2 r.1 (G.requests z.1 r.1 r.2))

theorem matchRows_eq (z : Bank P u c × Bank P u d) (l : G.Index) (b : Lane u) :
    G.matchRows z (l,b) = true ↔ ∃ a : Lane u,
    accepts (z.1 (P.groupOf u c (G.entry (l,b,a)))) (P.addr u c (G.entry (l,b,a))) ∧
    accepts (z.2 (P.groupOf u d (G.entry (l,b,a)))) (P.addr u d (G.entry (l,b,a))) := by
  have eq (a : Lane u) (ha : (G.extract z.1 (l,b)).2 = packed a) :
      G.requests z.1 l b = colWord u a := by rw [requests,ha]; rfl
  constructor
  · intro hm
    let a := (colWord u).symm (G.requests z.1 l b)
    have ha : (G.extract z.1 (l,b)).2 = packed a :=
      (bitsEquiv (bits u)).symm.injective ((colWord u).apply_symm_apply _).symm
    simp only [matchRows,arrived,header,Bool.and_eq_true,decide_eq_true_eq] at hm
    refine ⟨a,(G.extract_eq z.1 l b a).mp ⟨hm.1.1,ha⟩,?_⟩
    rw [(G.column l b a 0 a).mpr rfl]
    exact ⟨hm.1.2,hm.2.trans (G.replace_header l b a)⟩
  · rintro ⟨a,hx,hy⟩
    obtain ⟨hv,ha⟩ := (G.extract_eq z.1 l b a).mpr hx
    rw [(G.column l b a 0 a).mpr rfl] at hy
    simp only [matchRows,arrived,header,Bool.and_eq_true,decide_eq_true_eq,eq a ha,
      Equiv.symm_apply_apply,G.replace_header]
    exact ⟨⟨hv,hy.1⟩,hy.2⟩


abbrev Raw (u : ℕ) := Bool × Short u
abbrev Data := (G.Row → Raw u) × Bank P u d

def query (l : G.Index) (z : G.Data) : Sort.Query (Lane u) (Header u) (bits u) :=
  (fun b => toWord (u:=u) (z.1 (l,b)).2,G.header z.2 l)

theorem query_proj (l : G.Index) : Projection (G.query l) := by
  apply projPair
  · rintro ⟨b,i⟩
    exact ((toWord_proj u).comp
      (Projection.snd.comp ((Sort.get_proj (l,b)).comp Projection.fst))) i
  · rintro ⟨a,i⟩
    let j := G.entry (l,0,(colWord u).symm a)
    have hh : Projection (fun z : G.Data => G.header z.2 l a) :=
      projPair ((Sort.get_proj (P.groupOf u d j)).comp Projection.snd)
        (Projection.const (packed (P.addr u d j)))
    exact hh i

def route (z : G.Data) (l : G.Index) := (G.query l z).2 ∘ (G.query l z).1

theorem route_cost : Computes G.route
    (Fintype.card G.Row * (30000 * (1+8*u)^3)) := by
  have hh (l : G.Index) := (Sort.lookup_cost (Header u)
    (show Fintype.card (Lane u) = 2^(bits u) from side u)).pre (G.query_proj l)
  have hc := Computes.assemble (f:=G.route) hh
  apply hc.mono
  rw [Fintype.card_prod,side,Nat.mul_assoc (Fintype.card G.Index)]
  apply Nat.mul_le_mul_left
  rw [show 8*(u/8) = bits u from rfl, mul_comm 10000, mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have h₁ : bits u + 1 ≤ 1 + 8*u := by unfold bits; omega
  have h₂ : bits u + 1 + width (Header u) ≤ 3*(1+8*u) := by
    simp only [Header,Rec,Full,Bits,width_prod,width_bool,width_array,Fintype.card_fin]
    omega
  calc
    _ ≤ 10000 * ((1+8*u)^2 * (3*(1+8*u))) := by gcongr
    _ = _ := by ring

theorem matchRows_cost :
    Computes G.matchRows (Fintype.card G.Row * (31000 * (1+8*u)^3)) := by
  have hin := (G.extract_cost.pre (Projection.fst (B:=Bank P u d))).pair
    (Computes.proj Projection.snd)
  let T := G.Data × (G.Index → Lane u → Header u)
  let f (z : T) (r : G.Row) :=
    arrived (u:=u) (slot h.symm) r.2 ((z.1.1 r).1,z.2 r.1 r.2)
  have hf (r : G.Row) : Computes (fun z => f z r) (8*u*66+102) := by
    have hl : Projection (fun z : T => (z.1.1 r).1) :=
      Projection.fst.comp ((Sort.get_proj r).comp (Projection.fst.comp Projection.fst))
    have hr : Projection (fun z : T => z.2 r.1 r.2) :=
      (Sort.get_proj r.2).comp ((Sort.get_proj r.1).comp Projection.snd)
    exact (arrived_cost (slot h.symm) r.2).pre (projPair hl hr)
  have hj := (Computes.proj (Projection.self G.Data)).pair G.route_cost
  apply ((hin.seq hj).seq (Computes.assemble (f:=f) hf)).mono
  simp only [Nat.add_zero,Nat.zero_add,← Nat.mul_add,Row]
  apply Nat.mul_le_mul_left
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  omega

end Layout
end UnitaryQFT.Voting.Grid
