import HexagonV2.CheckCost.Measure

/-!
# Size and depth of one complete coherent test
-/

noncomputable section
namespace HexagonV2.CheckCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def scale (C D M : ℕ) := 50000*(C+D+M+1)^3

theorem measure_gates {u v : ℕ} (hj : v ≤ C*u) (hs : s ≤ 2*q)
    (ha : a ≤ C*q) (hu : 0 < u) (hq : 0 < q) :
    gateBound u v s a (D*u*q) (C*q) M ≤ scale C D M*u*q := by
  have ha' : s+a ≤ (2+C)*q := by rw [add_mul]; omega
  have hn : u ≤ u*q := Nat.le_mul_of_pos_right _ hq
  have hp : 1 ≤ u*q := Nat.mul_pos hu hq
  have hj' : v+1 ≤ (C+1)*u*q := by
    have := Nat.mul_le_mul_left C hn
    rw [add_mul,one_mul,add_mul,mul_assoc]
    omega
  have hb : 378*s+10 ≤ 766*q := by omega
  have he : s+a+1 ≤ (3+C)*q := by rw [add_mul]; omega
  have hp' : prepG u v s (D*u*q) (C*q) ≤
      C*u*(2*q*9)+(37*(D*u*q)+7*(u*(766*q)))+C*u*(7*(C*q)) := by
    unfold prepG
    gcongr
  simp only [gateBound,costG]
  calc
    _ ≤ (C*u*(2*q*9)+(37*(D*u*q)+7*(u*(766*q)))+C*u*(7*(C*q)))+
        (18*(D*u*q+C*u*((2+C)*q)*9+C*u*((M+70)*((3+C)*q))+M*((C+1)*u*q)+18*(u*q))+
         7*(C*u*(2*q*9)+(37*(D*u*q)+7*(u*(766*q)))+C*u*(7*(C*q)))) := by
      gcongr
      omega
    _ ≤ _ := by unfold scale; ring_nf; omega

theorem measure_depth {u v : ℕ} (hj : v ≤ C*u) (hs : s ≤ 2*q)
    (ha : a ≤ C*q) (hq : 0 < q) (hk : u ≤ 2^q) :
    depthBound v s a (D*q) (C*q) M ≤ scale C D M*q := by
  have hv : Nat.clog 2 v ≤ C+q := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact hj.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le hk)
  have hc : C ≤ C*q := Nat.le_mul_of_pos_right _ hq
  have hv' : Nat.clog 2 v+1 ≤ (C+2)*q := by rw [add_mul]; omega
  have hw : Nat.clog 2 (s+a)+1 ≤ (C+3)*q := by
    have := (round_length (s+a)).2
    rw [add_mul]
    omega
  unfold depthBound prepD costD scale
  have ha' := Nat.mul_le_mul_left (M+70) hw
  have hb' := Nat.mul_le_mul_left M hv'
  ring_nf at ha' hb' ⊢
  omega

def testOf (p : Ingredients I s) := fromProbes p.E p.threshold (0:Word p.a) (wordUnit p.gates)

theorem coherent_budget (C : ℕ) :
    ∃ c : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] {s q : ℕ}
      (p : Ingredients I s), p.budget q C → s ≤ 2*q → 0 < q →
      0 < Fintype.card I → Fintype.card I ≤ 2^q →
      Chosen (testOf p).unitary (c*Fintype.card I*q) (c*q) := by
  obtain ⟨M,hm⟩ := threshold_cost
  obtain ⟨D,hd⟩ := encoder_budget C
  refine ⟨scale C D M,?_⟩
  intro I _ _ s q p h hs hq hu hn
  obtain ⟨hj,he,ha,hk⟩ := h
  obtain ⟨hf,ht⟩ := hd he hj hs hq hn
  exact (measured (t:=p.threshold) hm (prepare_word s hk) hf ht).mono
    (measure_gates hj hs ha hu hq) (measure_depth hj hs ha hq hn)

end HexagonV2.CheckCost
