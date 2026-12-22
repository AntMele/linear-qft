import HexagonV2.Lookup.BatchLayout

/-!
# Verified local and global bit tests

The local readers run in parallel on separate tables. A single
sparse reader serves all distant requests. The population test,
the verification and the description masks all meet the same gate
and depth bounds.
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

variable {h v : ℕ}

namespace Combined

theorem costs (a b : ℕ) :
    ∃ r t : ℕ, ∀ {n h k v u : ℕ} (R : Combined n h k v u a b), BatchShape n h v u →
      Cost (batchSize n v u) (u+1) r R.verify ∧ Cost (batchSize n v u) (u+1) t R.charge := by
  obtain ⟨p,hp⟩ := threshold_cost
  obtain ⟨g,hg⟩ := Local.combine
  obtain ⟨c,hc⟩ := nearby_cost
  obtain ⟨d,hd⟩ := distant_cost
  refine ⟨?r,?t,fun {n h k v u} R e => ?main⟩
  case main =>
    have s := e.scale
    have hu := Nat.add_le_add_right e.local_le 1
    have hl : Fintype.card (Fin n) * 2^v ≤ batchSize n v u := by
      rw [Fintype.card_fin]; exact Nat.le_add_right _ _
    have hb : 2^u ≤ batchSize n v u := Nat.le_add_left _ _
    have hz := (Cost.copy s R.width_le).onSecond (Batch n h v u)
    have hshort := (((hc e).onFirst R.Coins).fork (hz.fst s)).output
      (split_layout _ _ _).symm
    have hlong := ((hd e).onFirst R.Coins).fork (hz.snd s)
    constructor
    · have hdata := Cost.copy s (data_width n v u)
      have ht := ((Cost.as_cost R.groups.computes).rows (Fin n) hl).rebase le_rfl hu
      have hy := (Cost.as_cost R.wide.computes).rebase hb le_rfl
      have ht1 := ((hshort.tensor (hdata.fst s)).output (split_layout _ _ _).symm).seq ht
      have ht2 := (hlong.tensor (hdata.snd s)).seq hy
      exact (ht1.all s hp).both ht2 s hg
    · have hs := ((Cost.as_cost R.groups.costs).rows (Fin n) hl).rebase le_rfl hu
      have hw := (Cost.as_cost R.wide.costs).rebase hb le_rfl
      exact (hshort.seq hs).fork (hlong.seq hw)

theorem build (R : Combined n h k v u a b)
    (hv : Cost (batchSize n v u) (u+1) r R.verify)
    (hc : Cost (batchSize n v u) (u+1) t R.charge)
    (hl : Cost (batchSize n v u) (u+1) l
      (fun x : Batch n h v u => decide (globals x ≤ 2^k))) :
    Nonempty (BatchReader n h k v u (a+b+r+t+l)) := by
  refine ⟨⟨R.Coins,R.mask,R.expected,R.charge,R.verify,
    R.width_le.trans (Nat.mul_le_mul_right _ (by omega)),?_,
    (hv.mono (by omega)).comp,(hc.mono (by omega)).comp,(hl.mono (by omega)).comp,
    R.valid,R.correct⟩⟩
  exact fun x hx => (R.price_bound x hx).trans (Nat.mul_le_mul_right _ (by omega))

end Combined

theorem batch_reading (F : Transport.Family s c) : ∃ t : ℕ, BatchReading t := by
  obtain ⟨a,ha⟩ := reading F
  obtain ⟨b,hb⟩ := sparse_reading F
  obtain ⟨r,t,hc⟩ := Combined.costs a b
  obtain ⟨l,hl⟩ := capacity_cost
  refine ⟨a+b+r+t+l,fun n h k v u hv hn hh hk => ?_⟩
  obtain ⟨G⟩ := ha (2^h) v hh
  obtain ⟨W⟩ := hb _ k u hn hk
  let R : Combined n h k v u a b := ⟨G,W⟩
  have e : BatchShape n h v u := ⟨hv,hn⟩
  obtain ⟨hf,hg⟩ := hc R e
  exact R.build hf hg (hl e k)

end HexagonV2.Lookup
