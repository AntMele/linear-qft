import HexagonV2.Factorial.GuardCost

/-!
# A common budget for the sort and the rows

The payload contains two indices and two endpoints. Allowing a fixed
multiple of the width in the sorting theorem absorbs those fields
without changing the dependence on the number of rows.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- The extra constant places include the activity bits even for width zero. -/
def sortWidth (p : ℕ) := 14*p+13
def sortCharge (b : ℕ) := b*14^3
def gates (n p H : ℕ) := n*(H*(p+1)+(p+1)^3)

theorem indexKey_cost (p : ℕ) :
    Computes (indexKey (p:=p)) (10*(sortWidth p + 1)) (10*(sortWidth p + 1)) := by
  apply (((Pick.fst (Word p × Word p) (Ends p)).compute).output (Wiring.join p p)).mono
  · simp only [width_prod, width_word, sortWidth]
    omega
  · omega

theorem sorter_exists (hs : Sorting 10 b) (hk : k ≤ 2*p) :
    Nonempty (SortingRows (2^k) p (sortWidth p) b) := by
  apply hs _ indexKey _ _ _ (indexKey_cost p)
  · unfold sortWidth; omega
  · simp only [Payload, Ends, Endpoint, width_prod, width_word, width_bool, sortWidth]
    omega
  · unfold sortWidth; omega

theorem sort_scale (n p b : ℕ) :
    b*n*(sortWidth p+1)^3 = sortCharge b*n*(p+1)^3 := by
  unfold sortWidth sortCharge
  ring

theorem sort_width (S : SortingRows n p (sortWidth p) b) :
    width S.Coins ≤ sortCharge b*n*(p+1)^3 := S.width_le.trans_eq (sort_scale _ _ _)

theorem sort_price (S : SortingRows n p (sortWidth p) b) (hH : 0 < H)
    (hc : Requested d addr) (hs : Sized H j J d) :
    price (routeMask S hH (describe j J addr)) ≤
      sortCharge b*(2*(total j + total J)/H)*(p+1)^3 := by
  apply (S.price_le _).trans
  rw [sort_scale]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (packets_count hc hs hH _))

theorem gates_local (n p H : ℕ) : n*(H*(p+1)) ≤ gates n p H :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem gates_sort (n p H : ℕ) : n*(p+1)^3 ≤ gates n p H :=
  Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem gates_word (n p H : ℕ) : n*(p+1) ≤ gates n p H :=
  (Nat.mul_le_mul_left n (le_self_pow₀ (by omega : 1 ≤ p+1)
    (by decide : (3:ℕ) ≠ 0))).trans (gates_sort _ _ _)

theorem gates_pos (k p H : ℕ) : 0 < gates (2^k) p H := by unfold gates; positivity

theorem sorting_cost (S : SortingRows n p (sortWidth p) b) (H : ℕ) :
    Cost (gates n p H) (p+1) (sortCharge b) S.run := by
  apply Cost.of_comp S.computes
  · rw [sort_scale, mul_assoc]
    exact Nat.mul_le_mul_left _ (gates_sort _ _ _)
  · unfold sortWidth sortCharge
    ring_nf
    omega

theorem coin_copy (S : SortingRows n p (sortWidth p) b) (H : ℕ) :
    Cost (gates n p H) (p+1) (9*sortCharge b+9) (fun x : S.Coins => x) := by
  refine Cost.of_comp (Computes.copy S.Coins) ?_ (by ring_nf; omega)
  have he := sort_width S
  rw [mul_assoc] at he
  have hw := he.trans (Nat.mul_le_mul_left _ (gates_sort n p H))
  rw [mul_comm _ 9, add_mul, mul_assoc]
  exact (Nat.mul_le_mul_left _ hw).trans (Nat.le_add_right _ _)

theorem packets_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p → ∀ (n : ℕ) (hH : 0 < 2^h),
      Cost (gates n p (2^h)) (p+1) c (packets (n:=n) (p:=p) hH) := by
  obtain ⟨c,hc⟩ := packet_cost
  refine ⟨c,fun {p h} hh n hH => ?_⟩
  have he := (hc hh hH).rows (Fin n) (m:=gates n p (2^h))
    (by rw [Fintype.card_fin]; exact gates_local _ _ _)
  exact he.input (split_layout _ (Meta p) (Draws p (2^h))).symm

end HexagonV2.Factorial
