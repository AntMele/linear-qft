import HexagonV2.Factorial.SortCost

/-!
# Running the verifier

Keep the local flag, run the sort, and check its adjacent endpoints.
The last Boolean operation combines the three flags and returns the
mask unchanged.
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

private abbrev Verdicts (n p : ℕ) (A : Type) := Bool × Table (Payload p) n × Bool × A

private def mergeBits {A : Type} (z : Verdicts n p A) : Bool × A :=
  (accept (z.2.2.1,z.1,testLinks z.2.1), z.2.2.2)

private theorem merge_cost {S : SortingRows (2^k) p (sortWidth p) b}
    (ht : Cost (2^k*(p+1)) (p+1) c (testLinks (n:=2^k) (p:=p)))
    (ha : Computes accept a a) (H : ℕ) :
    Cost (gates (2^k) p H) (p+1) ((10+(10+c)+a)+(9*sortCharge b+9))
      (mergeBits (A:=S.Coins) (n:=2^k) (p:=p)) := by
  let V := Verdicts (2^k) p S.Coins
  have hn := gates_pos k p H
  have h1 : Cost (gates (2^k) p H) (p+1) 10 (fun z : V => z.2.2.1) :=
    Cost.of_comp (((Pick.fst Bool S.Coins).compute.onSecond
      (Table (Payload p) (2^k))).onSecond Bool) (by rw [width_bool]; omega) (by omega)
  have h2 : Cost (gates (2^k) p H) (p+1) 10 (fun z : V => z.1) :=
    Cost.of_comp (Pick.fst _ _).compute (by rw [width_bool]; omega) (by omega)
  have h3 : Cost (gates (2^k) p H) (p+1) c (fun z : V => testLinks z.2.1) :=
    Cost.of_comp ((ht.comp.onFirst (Bool × S.Coins)).onSecond Bool)
      (Nat.mul_le_mul_left _ (gates_word _ _ _)) le_rfl
  have h4 : Cost (gates (2^k) p H) (p+1) a accept :=
    Cost.of_comp ha (Nat.le_mul_of_pos_right _ hn) (Nat.le_mul_of_pos_right _ (by omega))
  have h5 := (((coin_copy S H).onSecond Bool).onSecond
    (Table (Payload p) (2^k))).onSecond Bool
  exact ((h1.fork (h2.fork h3)).seq h4).fork h5

theorem verify_cost (b : ℕ) :
    ∃ c : ℕ, ∀ {p k h : ℕ}, k ≤ 2*p → h ≤ p →
      ∀ (S : SortingRows (2^k) p (sortWidth p) b) (hH : 0 < 2^h),
      Cost (gates (2^k) p (2^h)) (p+1) c (verify S hH) := by
  obtain ⟨a,ha⟩ := Local.boolean accept
  obtain ⟨t,ht⟩ := tests_cost
  obtain ⟨r,hr⟩ := packets_cost
  refine ⟨?c,fun {p k h} hk hh S hH => ?_⟩
  swap
  obtain ⟨h₁,h₂⟩ := ht hk hh
  have hl : Cost (gates (2^k) p (2^h)) (p+1) t
      (testAll (n:=2^k) (p:=p) (H:=2^h)) :=
    Cost.of_comp h₁.comp (Nat.mul_le_mul_left _ (gates_local _ _ _)) le_rfl
  have hp := (hr hh (2^k) hH).tensor (coin_copy S (2^h))
  have hs := hp.seq (sorting_cost S (2^h))
  exact ((hl.onFirst S.Coins).fork hs).seq (merge_cost (S:=S) h₂ ha (2^h))

end HexagonV2.Factorial
