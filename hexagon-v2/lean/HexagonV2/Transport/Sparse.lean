import HexagonV2.Transport.Pack

/-!
# Compacting from an arbitrary larger binary scale

At a given scale the active set fixes exactly d bits per surviving
row. The label array is the composition of the independently certified
one-board maps.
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

structure SparsePlan (m s k u d c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  labels : Marks m → Fin (slots s k) → Option (Fin m)
  mask : Marks m → Coins
  expected : Marks m → Coins
  script : ∀ (A : Type) [Reg A],
    Script (Replicate.Rows m A) (Replicate.Rows (slots s k) A) Coins
  packed : ∀ x, (support x).card ≤ 2^k → Packed x (labels x)
  price_le : ∀ x, (support x).card ≤ 2^k → price (mask x) ≤ d * (support x).card * (u+1)
  answers : ∀ (A : Type) [Reg A] (x : Marks m) (y : Fin m → A),
    (support x).card ≤ 2^k → Blank x y →
      (script A).Answers (x,y) (rows (labels x) y) (mask x) (expected x)
  budget : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    (script A).Many (slots s u) u (width A) (Script.scale c)

attribute [instance] SparsePlan.reg SparsePlan.finite SparsePlan.decEq

namespace SparsePlan

def last (G : Board m (slots s k) k d b) (hc : Layers d b c) (hm : m ≤ slots s k) :
    SparsePlan m s k k d (allot c d 100) where
  Coins := Pins m d
  labels := G.link
  mask := charge d
  expected := wires G.port (k+1)
  script A _ := G.compact A
  packed := G.packed
  price_le x _ := by
    rw [charge_price]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  answers A _ x y _ hy := G.compact_answers x y hy
  budget A _ _ _ := (G.compact_cost hc A hm le_rfl).start

variable (G : Board m (slots s u) u d b) (P : SparsePlan (slots s u) s k u d (allot c d 100))

def push (hc : Layers d b c) (hu : k ≤ u) (hm : m ≤ slots s (u+1)) :
    SparsePlan m s k (u+1) d (allot c d 100) where
  Coins := Pins m d × P.Coins
  labels x := follow (G.link x) (P.labels (fun j => (G.link x j).isSome))
  mask x := (charge d x,P.mask (fun j => (G.link x j).isSome))
  expected x := (wires G.port (u+1) x,P.expected (fun j => (G.link x j).isSome))
  script A _ := (G.compact A).seq (P.script A)
  packed x hx := by
    have hg : Packed x (G.link x) := by
      intro T _
      exact G.packed x (hx.trans (Nat.pow_le_pow_right (by decide) hu))
    intro T _
    exact hg.follow (P.packed _ (hg.card.trans_le hx))
  price_le x hx := by
    have hg : Packed x (G.link x) := by
      intro T _
      exact G.packed x (hx.trans (Nat.pow_le_pow_right (by decide) hu))
    have hp := P.price_le _ (hg.card.trans_le hx)
    rw [hg.card] at hp
    simp only [price_prod,charge_price]
    rw [mul_add _ (u+1),mul_one,add_comm]
    exact Nat.add_le_add_right hp _
  answers A _ x y hx hy := by
    have hg : Packed x (G.link x) := by
      intro T _
      exact G.packed x (hx.trans (Nat.pow_le_pow_right (by decide) hu))
    have hh := hg.card.trans_le hx
    have ht := P.answers A _ _ hh (rows_blank _ y)
    rw [← rows_follow (P.packed _ hh) y]
    exact (G.compact_answers x y hy).seq ht
  budget A _ _ _ := by
    have hn : slots s u ≤ slots s (u+1) := by rw [slots_succ]; omega
    have hh := (G.compact_cost hc A hm hn).larger le_rfl (Nat.le_succ u) le_rfl
    rw [slots_succ] at hh ⊢
    exact hh.step (P.budget A)

theorem sparse (S : Stock s d b) (hc : Layers d b c) (hu : k ≤ u)
    (hm : m ≤ slots s u) : Nonempty (SparsePlan m s k u d (allot c d 100)) := by
  induction hu generalizing m with
  | refl => exact ⟨last (S.board m k (by omega)) hc hm⟩
  | @step u h ih =>
    obtain ⟨P⟩ := ih (m:=slots s u) le_rfl
    exact ⟨push (S.board m u (by rwa [slots_succ] at hm)) P hc h hm⟩

end SparsePlan

end HexagonV2.Transport
