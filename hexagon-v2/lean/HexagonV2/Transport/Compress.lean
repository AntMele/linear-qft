import HexagonV2.Transport.Clean

/-!
# Verified compaction of an arbitrary sparse input

The number of destination slots is a fixed multiple of the requested
capacity. Only the active rows contribute to the description length.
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

theorem input_room (h : m ≤ 2^u) (s : ℕ) : m ≤ slots s u := by
  exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem rows_width (A : Type) [Reg A] (m : ℕ) :
    width (Replicate.Rows m A) = m * (width A+1) := by
  simp only [Replicate.Rows,Marks,width_prod,width_array,Fintype.card_fin,width_bool]
  ring

theorem slots_mono (s : ℕ) (h : k ≤ u) : slots s k ≤ slots s u :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

def SparsePlan.build (P : SparsePlan m s k u d c) (hu : k ≤ u) (hm : m ≤ 2^u)
    (hk : Mux a) (hc : Certifier q) (hd : d ≤ Script.scale c)
    {C : ℕ} (hC : allowance s (Script.scale c) (a+30) q ≤ C) :
    Compressor m (slots s k) k u C where
  Coins := P.Coins
  labels := P.labels
  mask := P.mask
  expected := P.expected
  run A _ _ _ := (P.script A).render cleanRows
  width_le := ((P.budget Unit).width_le.trans (allowance_width s _ (a+30) q u)).trans
    (Nat.mul_le_mul_right _ hC)
  price_le x hx := (P.price_le x hx).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (hd.trans ((allowance_price ..).trans hC))))
  packed := P.packed
  computes A _ _ _ := by
    have hh := (P.budget A).render hc (clean_rows_cost hk A (input_room hm s) u)
      (by rw [rows_width]; exact Nat.mul_le_mul_right _ (input_room hm s))
      (by rw [rows_width]; exact Nat.mul_le_mul_right _ (slots_mono s hu))
    exact hh.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)) (Nat.mul_le_mul_right _ hC)
  valid A _ _ _ x y z hx := (P.answers A x _ hx (dark_blank x y)).valid z
  correct A _ _ _ x y z hx hz := by
    have hv := (P.answers A x _ hx (dark_blank x y)).correct hz
    rw [Packed.dark (P.packed x hx) y] at hv
    exact hv

def Stock.compressor (S : Stock s d b) (hl : Layers d b c)
    (hk : Mux a) (hc : Certifier q)
    {C : ℕ} (hC : allowance s (Script.scale (allot c d 100)) (a+30) q ≤ C)
    (m k u : ℕ) (hu : k ≤ u) (hm : m ≤ 2^u) :
    Compressor m (slots s k) k u C :=
  (Classical.choice (SparsePlan.sparse S hl hu (input_room hm s))).build hu hm hk hc
    (by unfold Script.scale allot; omega) hC

end HexagonV2.Transport
