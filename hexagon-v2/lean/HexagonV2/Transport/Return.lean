import HexagonV2.Transport.Join

/-!
# Compacting the ranks on the way back

The returning records and the saved odd rows are active. We also
charge the ports of any nonempty original row with an even count,
forcing its unused payload to stay behind. This adds at most one
additional charged row per nonzero multiplicity.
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

def present (v : Labels m n p) : Marks n := fun i => (v i).isSome

def moving (x : Counts m p) (z : Marks n) : Marks (m+(n+n)) := cat (odd x) (cat z z)

def billable (x : Counts m p) (z : Marks n) : Marks (m+(n+n)) := cat (live x) (cat z z)

theorem present_merge (x : Counts m p) (v : Labels m n p) :
    present (merge x v) = moving x (present v) := by
  unfold moving merge present
  rw [cat_map _ _ Option.isSome,cat_map _ _ Option.isSome]
  congr 1
  · funext i
    cases e : odd x i <;> simp [saved,e]
  · simp [double]

theorem moving_card {x : Counts m p} {v : Labels m n p} (h : Requested (pairsOf x) v) :
    (support (moving x (present v))).card = total x := by
  rw [← present_merge]
  exact Requested.card (merge_requested h)

theorem billable_card {x : Counts m p} {v : Labels m n p} (h : Requested (pairsOf x) v) :
    (support (billable x (present v))).card ≤ 2*total x := by
  rw [billable,cat_card,cat_card]
  change _ + ((support (fun i => (v i).isSome)).card + _) ≤ _
  unfold present
  rw [h.card]
  have hl := live_le x
  have hh := total_half x
  omega

theorem Requested.follow {x : Counts m p} {v : Labels m n p}
    {sel : Fin l → Option (Fin n)} (hr : Requested x v) (hs : Packed (present v) sel) :
    Requested x (Transport.follow v sel) := by
  intro T _ f
  let g := fun i => ((v i).map f).getD 0
  trans ∑ j, ((sel j).map g).getD 0
  · refine sum_congr rfl fun j _ => ?_
    cases e : sel j <;> simp [e,Transport.follow,g]
  rw [hs g,←hr f]
  refine sum_congr rfl fun i _ => ?_
  cases e : v i <;> simp [e,g,present]

namespace Board

variable (G : Board (m+(n+n)) l k d b)

def returned (x : Counts m p) (v : Labels m n p) : Labels m l p :=
  follow (merge x v) (G.link (moving x (present v)))

theorem returned_requested {x : Counts m p} {v : Labels m n p}
    (h : Requested (pairsOf x) v) (hx : total x ≤ 2^k) :
    Requested x (G.returned x v) := by
  unfold returned
  intro T _
  apply Requested.follow (merge_requested h)
  rw [present_merge]
  intro T _
  exact G.packed _ (by rw [moving_card h]; exact hx)

end Board

end HexagonV2.Transport
