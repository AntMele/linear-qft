import HexagonV2.Lookup.CompactCost

/-!
# Verified multiselection from a longer list

The input can have one request slot per address-width word, provided
the number of active slots satisfies the smaller capacity bound.
The verifier itself enforces that bound.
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

namespace PackedReader

theorem costs (a b : ℕ) :
    ∃ r t : ℕ, ∀ {n m k u : ℕ} (D : PackedReader n m k u a b), n*(u+1) ≤ 2^u →
      Cost (2^u) (u+1) r D.verify ∧ Cost (2^u) (u+1) t D.charge := by
  obtain ⟨p,hp⟩ := threshold_cost
  obtain ⟨g,hg⟩ := Local.combine
  refine ⟨?r,?t,fun {n m k u} D hn => ?main⟩
  case main =>
    have s := Scale.table u
    have hu := (Nat.le_mul_of_pos_right _ (by omega : 0 < u+1)).trans hn
    have hx := (Cost.copy s (inputs hn)).onFirst D.Coins
    have hc := (Cost.copy s D.width_le).onSecond (Queries n u)
    have hpack := (hx.fork (hc.fst s)).seq D.packing_cost
    have hshort := (hpack.fst s).fork (hc.snd s)
    constructor
    · have hlim := (limit_population hp (Probe u) hu (2^k)).onFirst D.Coins
      have hgood := hlim.both ((hpack.snd s).fst s) s hg
      have hw : width (Word (2^u)) ≤ 1*2^u := by simp
      have htest := (hshort.tensor (Cost.copy s hw)).seq (Cost.as_cost D.reader.computes)
      exact (hgood.onFirst (Word (2^u))).both htest s hg
    · exact ((hpack.snd s).snd s).fork (hshort.seq (Cost.as_cost D.reader.costs))

theorem build (D : PackedReader n m k u a b)
    (hv : Cost (2^u) (u+1) r D.verify) (hc : Cost (2^u) (u+1) t D.charge) :
    Nonempty (SparseReader n k u (a+b+r+t)) := by
  refine ⟨⟨D.Coins,D.mask,D.expected,D.charge,D.verify,
    D.width_le.trans (Nat.mul_le_mul_right _ (by omega)),?_,(hv.mono (by omega)).comp,
    (hc.mono (by omega)).comp,D.valid,D.correct⟩⟩
  intro x hx
  exact (D.price_bound hx).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end PackedReader

theorem sparse_reading (F : Transport.Family s a) : ∃ c : ℕ, SparseReading c := by
  obtain ⟨c,hc⟩ := reading F
  let b := paddedRate (slack s) c
  obtain ⟨r,t,h⟩ := PackedReader.costs a b
  refine ⟨a+b+r+t,fun n k u hn hk => ?_⟩
  obtain ⟨l,hl,hm,hu,hs⟩ := level_choice hn hk
  obtain ⟨R⟩ := padded_reading s hc k u hk
  let D : PackedReader n (2^s*2^k) k u a b :=
    ⟨l,hu,hs,F.compress n k l hl hm,R⟩
  obtain ⟨hv,ht⟩ := h D hn
  exact D.build hv ht

end HexagonV2.Lookup
