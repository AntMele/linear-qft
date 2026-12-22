import HexagonV2.Lookup.Checks

/-!
# Cost of matching the lists

The two sorts carry short records. Only the parallel selectors
touch the copied table data.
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

namespace Ledger

theorem width_le (L : Ledger q d n u c) (h : Shape q d n u) :
    width L.Coins ≤ (2*c+1)*volume n d u := by
  rw [width_prod,width_prod]
  have hw := Nat.mul_le_mul_left c (Shape.sort n d u)
  have he := L.requests.width_le
  have hf := L.copies.width_le
  have hp := h.choices
  rw [← mul_assoc] at hw
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem cost (c : ℕ) :
    ∃ r : ℕ, ∀ {q d n u : ℕ} (L : Ledger q d n u c), Shape q d n u →
      Cost (volume n d u) (u+1) r L.run := by
  obtain ⟨t,ht⟩ := threshold_cost
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨p,hp⟩ := testRows_cost
  obtain ⟨a,ha⟩ := Local.combine
  refine ⟨?r,fun {q d n u} L h => ?_⟩
  swap
  have s := h.scale
  have hx := ((Cost.copy s h.jobs).onFirst (Copies q d n)).onFirst L.Coins
  have hy := ((Cost.copy s h.copies).onSecond (Jobs q d n)).onFirst L.Coins
  have hc := (Cost.copy s (L.width_le h)).onSecond (Jobs q d n × Copies q d n)
  have ht1 := hx.fork (hc.fst s)
  have ht2 := hy.fork ((hc.snd s).fst s)
  have hv := ht1.seq (Cost.of_sort L.requests.computes d)
  have hu := ((ht2.seq (fillRows_cost hm h)).fork ((hc.snd s).snd s)).seq
    (Cost.of_sort L.copies.computes d)
  have hmatch := ((hu.fst s).seq (strip_cost h)).equal (hv.fst s) s ht
  have hb := (((hv.snd s).fst s).both ((hu.snd s).fst s) s ha).both hmatch s ha
  have hmask := ((hv.snd s).snd s).fork ((hy.seq (choicePins_cost h)).fork ((hu.snd s).snd s))
  exact (hb.fork (ht2.seq (hp h))).fork hmask

end Ledger

end HexagonV2.Lookup
