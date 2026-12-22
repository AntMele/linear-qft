import HexagonV2.Degrees.Read
import HexagonV2.Arithmetic.Total

/-!
# Testing the total degree without overflow

Widen each summand before adding. The extra bits are enough even for
lists that fail the final cutoff.
-/

noncomputable section
namespace HexagonV2.Degrees
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Transport
open HexagonV2.Arithmetic HexagonV2.Expansion HexagonV2.Marks HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Multiplicity
open UnitaryQFT.Preprocessing.Wired.Select
open scoped Classical
variable {p g n s k w c a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem total_lt (x : Counts n p) (h : n ≤ 2^w) :
    Transport.total x < 2^(p+w) := by
  by_cases hn : n=0
  · subst n; simp [Transport.total]
  haveI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  calc
    _ < ∑ _ : Fin n, 2^p :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ZMod.val_lt (x i))
    _ = 2^p*n := by simp [mul_comm]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ h

theorem wide_sum : ∃ c : ℕ, ∀ (n p w : ℕ),
    Computes (fun x : Counts n p => (Transport.total x : Word (p+w)))
      (c*((n+1)*(p+w+1))) (c*(Nat.clog 2 n+p+w+1)) := by
  obtain ⟨t,ht⟩ := total_cost
  refine ⟨t+12,fun n p w => ?_⟩
  have hw := ((pick_widen (p+w) p).compute.rows (Fin n)).seq (ht n (p+w))
  apply (hw.change ?_).mono
  · rw [Fintype.card_fin,width_word]
    ring_nf; omega
  · ring_nf; omega
  · intro x; simp only [Transport.total,Nat.cast_sum,widen]

theorem test_cap : ∃ c : ℕ, ∀ {g p : ℕ}, g ≤ 2^p → ∀ t : ℕ,
    Computes (fun x : Counts g p => decide (degree x ≤ t))
      (c*((g+1)*(p+1))) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := wide_sum
  refine ⟨3*a+1000,fun {g p} hg t => ?_⟩
  have hh := (ha g p p).seq (compare_cost (p+p) t)
  apply (hh.change ?_).mono
  · ring_nf; omega
  · have hc := Nat.mul_le_mul_left a
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hg)
    ring_nf at hc ⊢
    omega
  · intro x
    rw [ZMod.val_natCast_of_lt (total_lt x hg)]
    rfl

end HexagonV2.Degrees
