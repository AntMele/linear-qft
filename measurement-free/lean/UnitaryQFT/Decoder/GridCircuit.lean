import UnitaryQFT.Decoder.Grid

/-! Address circuits for Appendix F. A record is a validity bit and a
local address. Subtracting the address of the first entry by XOR leaves
the destination column in the selected bits and zeros elsewhere. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Locate
open Encoding hiding Bits
variable {u t n : ℕ}

def packed (x : AddressBits u) : Bits (8*u) := fun j => toBit (x j)

def xorBits (x y : Bits n) : Bits n := fun i => x i ^^ y i

theorem packed_add (x y : AddressBits u) :
    packed (x+y) = xorBits (packed x) (packed y) :=
  funext fun j => bit_add (x j) (y j)

theorem xor_eq (x y z : Bits n) : xorBits x y = z ↔ x = xorBits y z := by
  simp only [funext_iff,xorBits]
  apply forall_congr'
  intro i
  cases x i <;> cases y i <;> cases z i <;> decide

abbrev Short (u : ℕ) := Bits (8*(u/8))
abbrev Full (u : ℕ) := Bits (8*u)

def select (r : Fin 8) (x : Full u) : Short u := fun l => x (index r l)

def insertBits (r : Fin 8) (x : Short u) : Full u :=
  fun i => if h : (i.val/8)%8 = r.val ∧ i.val/64 < u/8 then
    x ⟨8*(i.val/64)+i.val%8, by omega⟩ else false

theorem insert_packed (r : Fin 8) (x : Lane u) :
    insertBits (u:=u) r (packed x) = packed (putBits r x) := by
  funext j
  simp only [insertBits,packed,putBits,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split <;> rfl

theorem select_insert (r : Fin 8) (x : Short u) :
    select r (insertBits (u:=u) r x) = x := by
  funext i
  have hi : ((index r i).val/8)%8 = r.val ∧ (index r i).val/64 < u/8 := by
    unfold index; simp only; omega
  rw [select,insertBits,dif_pos hi]
  congr 1
  apply Fin.ext
  unfold index; simp only; omega

def accepts (z : Bool × Full u) (x : AddressBits u) :=
  z.1 = true ∧ z.2 = packed x

def rowTest (r : Fin 8) (z : Bool × Full u) : Bool × Short u :=
  (z.1 && decide (z.2 = insertBits r (select r z.2)),select r z.2)

def send (r : Fin 8) (base : Full u) (z : Bool × Full u) : Bool × Short u :=
  rowTest r (z.1,xorBits z.2 base)

def translate (r : Fin 8) (base : Full u) (a : Short u) : Full u :=
  xorBits base (insertBits r a)

theorem translates (r : Fin 8) (x : AddressBits u) (a : Lane u) :
    translate r (packed x) (packed a) = packed (x + putBits r a) := by
  rw [translate,insert_packed,packed_add]

theorem sends (r : Fin 8) (x : AddressBits u) (a : Lane u) (z : Bool × Full u) :
    accepts (send r (packed x) z) a ↔ accepts z (x + putBits r a) := by
  simp only [accepts,send,rowTest,Bool.and_eq_true,decide_eq_true_eq]
  rw [packed_add,← xor_eq]
  constructor
  · rintro ⟨⟨hv,he⟩,ha⟩
    exact ⟨hv,he.trans ((congrArg (insertBits (u:=u) r) ha).trans (insert_packed r a))⟩
  · rintro ⟨hv,he⟩
    rw [← insert_packed r a] at he
    rw [he,select_insert]
    exact ⟨⟨hv,rfl⟩,rfl⟩

theorem select_proj (r : Fin 8) : Projection (select (u:=u) r) :=
  fun p => .inr ⟨(index r p.1,p.2),fun _ => rfl⟩

theorem insert_proj (r : Fin 8) : Projection (insertBits (u:=u) r) := by
  rintro ⟨i,b⟩
  by_cases h : (i.val/8)%8 = r.val ∧ i.val/64 < u/8
  · refine .inr ⟨(⟨8*(i.val/64)+i.val%8,by omega⟩,b),fun x => ?_⟩
    simp only [at_array,insertBits,dif_pos h]
  · refine .inl ⟨false,fun x => ?_⟩
    simp only [at_array,insertBits,dif_neg h]
    rfl

theorem xor_cost : Computes (fun z : Bits n × Bits n => xorBits z.1 z.2) (n*5) := by
  rw [show n*5 = Fintype.card (Fin n)*5 by rw [Fintype.card_fin]]
  apply Computes.assemble
  intro i
  have hl : Projection (fun z : Bits n × Bits n => z.1 i) :=
    fun p => .inr ⟨Sum.inl (i,p),fun _ => rfl⟩
  have hr : Projection (fun z : Bits n × Bits n => z.2 i) :=
    fun p => .inr ⟨Sum.inr (i,p),fun _ => rfl⟩
  exact Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)

theorem translate_cost (r : Fin 8) :
    Computes (fun p : Full u × Short u => translate r p.1 p.2) (8*u*5) := by
  rw [← Nat.zero_add (8*u*5)]
  exact ((Computes.proj Projection.fst).pair
    (Computes.proj ((insert_proj (u:=u) r).comp Projection.snd))).seq xor_cost

theorem compare_cost : Computes (fun z : Bits n × Bits n => decide (z.1 = z.2)) (n*61) := by
  let f (z : Bits n × Bits n) (i : Fin n) := !(z.1 i ^^ z.2 i)
  have hc : ∀ i, Computes (fun z => f z i) 10 := by
    intro i
    have hl : Projection (fun z : Bits n × Bits n => z.1 i) :=
      fun p => .inr ⟨Sum.inl (i,p),fun _ => rfl⟩
    have hr : Projection (fun z : Bits n × Bits n => z.2 i) :=
      fun p => .inr ⟨Sum.inr (i,p),fun _ => rfl⟩
    exact (Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)).negate
  have hh := Computes.every (f:=f) hc
  rw [Fintype.card_fin] at hh
  convert hh using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,funext_iff,f]
  apply forall_congr'
  intro i
  cases z.1 i <;> cases z.2 i <;> decide

theorem rowTest_cost (r : Fin 8) : Computes (rowTest (u:=u) r) (8*u*61+51) := by
  have hs : Projection (fun z : Bool × Full u => select r z.2) :=
    (select_proj r).comp Projection.snd
  have hh := ((Computes.proj Projection.snd).pair
    (Computes.proj ((insert_proj r).comp hs))).seq compare_cost
  exact ((Computes.proj Projection.fst).conjunction hh).pair (Computes.proj hs) |>.mono (by omega)

theorem send_cost (r : Fin 8) (base : Full u) :
    Computes (send r base) (8*u*66+51) := by
  have hs : Computes (fun z : Bool × Full u => xorBits z.2 base) (8*u*5) := by
    rw [← Nat.zero_add (8*u*5)]
    exact ((Computes.proj Projection.snd).pair (Computes.proj (Projection.const base))).seq xor_cost
  exact (((Computes.proj Projection.fst).pair hs).seq (rowTest_cost r)).mono (by omega)

namespace Layout
variable {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color} {h : c ≠ d} (G : Layout P u h)

def extract (z : P.Layers u c → Bool × Full u) (l : G.Index × Lane u) :=
  let i := G.entry (l.1,l.2,0)
  send (slot h) (packed (P.addr u c i)) (z (P.groupOf u c i))

theorem extract_eq (z : P.Layers u c → Bool × Full u) (l : G.Index) (b a : Lane u) :
    accepts (G.extract z (l,b)) a ↔
    accepts (z (P.groupOf u c (G.entry (l,b,a)))) (P.addr u c (G.entry (l,b,a))) := by
  simp only [extract,sends]
  rw [(G.row l b a b 0).mpr rfl,← G.left]

theorem replace_header (l : G.Index) (b a : Lane u) :
    translate (slot h.symm) (packed (P.addr u d (G.entry (l,0,a)))) (packed b) =
      packed (P.addr u d (G.entry (l,b,a))) := by
  rw [translates,← G.right]

open scoped Classical in
theorem extract_cost :
    Computes G.extract (Fintype.card (G.Index × Lane u) * (8*u*66+51)) := by
  apply Computes.assemble
  intro l
  let i := G.entry (l.1,l.2,0)
  have he : Projection (fun z : P.Layers u c → Bool × Full u => z (P.groupOf u c i)) :=
    fun p => .inr ⟨(P.groupOf u c i,p),fun _ => rfl⟩
  exact (send_cost (slot h) (packed (P.addr u c i))).pre he
end Layout
end UnitaryQFT.Voting.Grid
