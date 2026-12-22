import HexagonV2.Transport.Assemble

/-!
# Physical circuits for ranked copying and sparse compaction

The constants are uniform in the number of sources, word size,
payload type and multiplicities. Every accepting choice of the free
port bits realizes the same labeled data and the same charge mask.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Lookup

def CopyPlan.build (P : CopyPlan m s k p d c) (hm : m ≤ 2^k)
    (hk : Mux a) (ht : Threshold t) (hc : Certifier q) (hd : 6*d ≤ Script.scale c)
    {C : ℕ} (hC : allowance s (Script.scale c) (a+t+60) q ≤ C) :
    Replicator m (slots s k) p k C where
  Coins := P.Coins
  labels := P.labels
  mask := P.mask
  expected := P.expected
  run A _ _ _ := (P.script A).render cleanSource
  width_le := ((P.budget Unit).width_le.trans (allowance_width s _ (a+t+60) q k)).trans
    (Nat.mul_le_mul_right _ hC)
  price_le x hx := (P.price_le x hx).trans
    (Nat.mul_le_mul_right _ (hd.trans ((allowance_price ..).trans hC)))
  requested := P.requested
  computes A _ _ _ := by
    have hh := (P.budget A).render hc (clean_source_cost hk ht A p (input_room hm s) k)
      (by rw [source_width]; exact Nat.mul_le_mul (input_room hm s) (by omega))
      (data_width _ _ _).le
    exact hh.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)) (Nat.mul_le_mul_right _ hC)
  valid A _ _ _ x y z hx := (P.answers A x _ hx (dark_blank (live x) y)).valid z
  correct A _ _ _ x y z hx hz := by
    have hv := (P.answers A x _ hx (dark_blank (live x) y)).correct hz
    rw [Requested.dark (P.requested x hx) y] at hv
    exact hv

def Stock.replicator (S : Stock s d b) (hl : Layers d b c)
    (hk : Mux a) (ht : Threshold t) (hc : Certifier q)
    {C : ℕ} (hC : allowance s (Script.scale (single c d t)) (a+t+60) q ≤ C)
    (m p k : ℕ) (hm : m ≤ 2^k) :
    Replicator m (slots s k) p k C :=
  (Classical.choice (CopyPlan.plan S hl ht k p (input_room hm s))).build hm hk ht hc
    (by unfold Script.scale single allot; omega) hC

theorem family : ∃ s c : ℕ, Nonempty (Family s c) := by
  obtain ⟨s,d,b,⟨S⟩⟩ := stock
  obtain ⟨c,hl⟩ := layers d b
  obtain ⟨a,hk⟩ := mux_cost
  obtain ⟨t,ht⟩ := Arithmetic.ge_cost
  obtain ⟨q,hc⟩ := certifier
  let U := allowance s (Script.scale (single c d t)) (a+t+60) q
  let V := allowance s (Script.scale (allot c d 100)) (a+30) q
  exact ⟨s,U+V,⟨⟨S.replicator hl hk ht hc (Nat.le_add_right U V),
    S.compressor hl hk hc (Nat.le_add_left V U)⟩⟩⟩

end HexagonV2.Transport
