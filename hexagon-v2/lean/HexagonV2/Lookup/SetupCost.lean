import HexagonV2.Lookup.SupplyCost

/-!
# Gate, depth and description bounds before choosing a block size

The verified program handles repeated queries with an arbitrary
power-of-two block length. Its cost separates the length of a copied
block from the cost of checking the short records.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

namespace Setup

theorem width_le (P : Setup q d n u a b c) (h : Shape q d n u) :
    width P.Coins ≤ (a+b+(2*c+1))*volume n d u := by
  rw [width_prod,add_mul (a+b)]
  exact Nat.add_le_add (P.supply.width_le h) (P.ledger.width_le h)

theorem busy_for (ht : Tester t) (h : Shape q d n u) :
    Cost (volume n d u) (u+1) ((t+30)*2) (busy (A:=Word q × Probe d) (n:=n)) := by
  have hn := Shape.slots n d u
  have hh := h.positive
  have hu : Nat.clog 2 n ≤ u := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.upper
  exact (Cost.as_cost (busy_cost ht _ _)).factor (by omega) (by omega)

theorem cost (a b c : ℕ) :
    ∃ r : ℕ, ∀ {q d n u : ℕ} (P : Setup q d n u a b c), Shape q d n u →
      Cost (volume n d u) (u+1) r P.run := by
  obtain ⟨t,ht⟩ := threshold_cost
  obtain ⟨e,he⟩ := Supply.cost a b
  obtain ⟨f,hf⟩ := Ledger.cost c
  obtain ⟨m,hm⟩ := Local.combine
  refine ⟨?r,fun {q d n u} P h => ?_⟩
  swap
  have s := h.scale
  have hx := ((Cost.copy s h.jobs).onFirst P.Coins).onFirst (Segments q d)
  have hy := (Cost.copy s h.segments).onSecond (Jobs q d n × P.Coins)
  have hr := ((Cost.copy s (P.width_le h)).onSecond (Jobs q d n)).onFirst (Segments q d)
  have hg := ((((hx.seq (busy_for ht h)).fork hy).fork (hr.fst s))).seq (he P.supply h)
  have hl := ((hx.fork (hg.fst s)).fork (hr.snd s)).seq (hf P.ledger h)
  have hv := (((hg.snd s).fst s).both ((hl.fst s).fst s) s hm).both ((hl.fst s).snd s) s hm
  exact hv.fork (((hg.snd s).snd s).fork (hl.snd s))

theorem price_le (P : Setup q d n u a b c) (h : Shape q d n u)
    {x : Jobs q d n} (hx : population x ≤ 2^q) :
    price (P.mask x) ≤ (a+b+2*c+1)*population x*(u+1)^3 := by
  have hu := Nat.le_self_pow (by decide : 3 ≠ 0) (u+1)
  have hp := Nat.mul_le_mul_left ((a+b)*population x)
    ((Nat.add_le_add_right h.q_le 1).trans hu)
  have hd := Nat.mul_le_mul_left (population x)
    ((Nat.add_le_add_right h.d_le 1).trans hu)
  apply (P.price_bound hx).trans
  apply (Nat.add_le_add (Nat.add_le_add_right hp _) hd).trans
  exact le_of_eq (by ring)

end Setup

end HexagonV2.Lookup
