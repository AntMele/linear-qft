import HexagonV2.Transport.Leaf

/-!
# Copy plans independent of the payload

All the choices, including the labels of the output slots, are fixed
before the data type is selected. We first establish the claim for
one requested copy and bound the size of every smaller problem.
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

structure CopyPlan (m s k p d c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  labels : Counts m p → Labels m (slots s k) p
  mask : Counts m p → Coins
  expected : Counts m p → Coins
  script : ∀ (A : Type) [Reg A],
    Script (Source m p A) (Replicate.Data (slots s k) p A) Coins
  requested : ∀ x, total x ≤ 2^k → Requested x (labels x)
  price_le : ∀ x, total x ≤ 2^k → price (mask x) ≤ 6*d*total x
  answers : ∀ (A : Type) [Reg A] (x : Counts m p) (y : Fin m → A),
    total x ≤ 2^k → Blank (live x) y →
      (script A).Answers (x,y) (ranked (labels x) y) (mask x) (expected x)
  budget : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    (script A).Many (slots s k) k (p+width A) (Script.scale c)

attribute [instance] CopyPlan.reg CopyPlan.finite CopyPlan.decEq

namespace CopyPlan

set_option maxHeartbeats 2400000 in
def last (G : Board m (slots s 0) 0 d b) (hc : Layers d b c) (ht : Threshold a)
    (hm : m ≤ slots s 0) (p : ℕ) : CopyPlan m s 0 p d (single c d a) where
  Coins := Pins m d
  labels x := G.returned x (vacant m p)
  mask x := charge d (billable x (present (vacant m p)))
  expected x := wires G.port 1 (moving x (present (vacant m p)))
  script A _ := G.leaf p A
  requested x hx := by
    intro T _
    exact G.returned_requested (m:=m) (n:=0) (vacant_requested hx) hx
  price_le x hx := by
    rw [charge_price]
    have he := Nat.mul_le_mul_left d (billable_card (vacant_requested hx))
    ring_nf at he ⊢
    omega
  answers A _ x y _ hy := by
    have ans := G.leaf_answers (A:=A) (p:=p) x y hy
    exact ans
  budget A _ _ _ := (G.leaf_cost hc ht p A hm le_rfl).start

end CopyPlan

namespace Board

variable (G : Board m n k d b)

def smaller (x : Counts m p) : Counts n p := lower x (G.link (paired x))

theorem enough (x : Counts m p) (h : total x ≤ 2^(k+1)) :
    Packed (paired x) (G.link (paired x)) := by
  intro T _
  exact G.packed _ (paired_le h)

theorem half (x : Counts m p) (h : total x ≤ 2^(k+1)) :
    2*total (G.smaller x) ≤ total x := by
  rw [smaller,lower_total (G.enough x h)]
  exact total_half x

theorem smaller_le (x : Counts m p) (h : total x ≤ 2^(k+1)) :
    total (G.smaller x) ≤ 2^k := by
  have hh := G.half x h
  rw [pow_succ] at h
  omega

end Board

namespace CopyPlan
variable (G : Board m n k d b) (P : CopyPlan n s k p d c)

def lifted (x : Counts m p) : Labels m (slots s k) p :=
  pullLabels (G.link (paired x)) (P.labels (G.smaller x))

theorem lifted_requested (x : Counts m p) (h : total x ≤ 2^(k+1)) :
    Requested (pairsOf x) (lifted G P x) := by
  intro T _
  exact pull_requested (G.enough x h) (P.requested _ (G.smaller_le x h))

omit [Fintype A] [DecidableEq A] in
theorem lifted_answers (x : Counts m p) (y : Fin m → A)
    (h : total x ≤ 2^(k+1)) :
    (P.script A).Answers (G.smaller x,(rows (G.link (paired x)) y).2)
      (ranked (lifted G P x) y) (P.mask (G.smaller x)) (P.expected (G.smaller x)) := by
  have hs := G.smaller_le x h
  have hh := P.answers A (G.smaller x) _ hs (lower_blank (G.enough x h) y)
  rw [pull_ranked (P.requested _ hs) y] at hh
  exact hh

end CopyPlan

end HexagonV2.Transport
