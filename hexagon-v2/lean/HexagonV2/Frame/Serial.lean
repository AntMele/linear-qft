import HexagonV2.Frame.All
import HexagonV2.Gates.Optimal

/-!
# Applying the same block successively

We instantiate the previously checked successive-block assembly with
the lists for the parallel construction. Each list must act jointly
on the data and the initialized work register. This stronger requirement
is what allows the work register to be reused.
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open UnitaryQFT.Preprocessing.Listing

theorem as_source (h : Parallel) :
    ∃ (c : ℕ) (f : ∀ P, Listing.Source P), ShortGenerator f 1 (2*c) ∧
      ∀ P : ℕ, 0 < P → Scheduled (f P).gates (c*(Nat.clog 2 (P+P)+1)) := by
  obtain ⟨c,hc⟩ := plain_lists h
  have one (P : ℕ) : ∃ t : Listing.Source P, 0 < P →
      t.Spec (2*c) P ∧ Scheduled t.gates (c*(Nat.clog 2 (P+P)+1)) := by
    by_cases hP : 0 < P
    · obtain ⟨a,L,ha,hg,hd,hm⟩ := hc P P hP _ le_rfl
      refine ⟨⟨a,L⟩,fun _ => ⟨?_,hd⟩⟩
      rw [Listing.Source.Spec,mul_right_comm 2 c P,mul_comm (2*P),two_mul]
      refine ⟨ha,hg,?_⟩
      rw [line_eq]
      exact Near.mono ((operator_error_iff _ _ (by positivity)).mpr hm.joint)
        (div_le_self (by positivity) (by norm_num))
    · exact ⟨⟨0,[]⟩,fun hp => (hP hp).elim⟩
  choose f hf using one
  refine ⟨c,f,?_,fun P hp => (hf P hp).2⟩
  intro P k _ hp
  obtain ⟨ha,hg,hv⟩ := (hf P (by omega)).1
  exact ⟨ha,hg,hv.mono (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

theorem successive (h : Parallel) :
    ∃ (c T : ℕ) (f : ∀ P, Listing.Source P), ShortGenerator f 1 (2*c) ∧
      (∀ P : ℕ, 0 < P → Scheduled (f P).gates (c*(Nat.clog 2 (P+P)+1))) ∧
      (∀ n m : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
        Serial (Listing.build f 1 n m hn) m (Listing.budget 1 (2*c)) ε) ∧
      (∀ n m : ℕ, ∀ hn : 0 < n, 0 < m →
        Listing.overhead f 1 n m hn ≤ T*(n*Preprocessing.digits n+m*Preprocessing.digits m)) := by
  obtain ⟨c,f,hf,hs⟩ := as_source h
  obtain ⟨T,ht⟩ := hf.outer (by decide)
  exact ⟨c,T,f,hf,hs,fun _ _ hn _ he =>
    serial_of_valid (hf.valid (by decide) hn he),fun n m hn hm => ht n hn m hm⟩

end HexagonV2.Frame
