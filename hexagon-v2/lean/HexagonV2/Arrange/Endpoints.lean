import HexagonV2.Arrange.Compute

/-!
# Implementing both changes of coordinates on the original wires
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def front (q g : ℕ) : In q g ≃ Out q g :=
  (leftDigits q g).trans (assembled q g)

theorem front_layout (q g : ℕ) : Wiring (front q g) :=
  (left_layout q g).trans (assembly_layout q g)

def first (q g : ℕ) : In q g ≃ In q g :=
  (Overlap.input (2^q) g).trans (front q g).symm

def lastMap (q g : ℕ) : In q g ≃ In q g :=
  (front q g).trans (Overlap.output (2^q) g)

theorem input_move :
    ∃ c, ∀ q g : ℕ, g+1 ≤ 2^q → Moves (first q g)
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨a,ha⟩ := advance_move
  refine ⟨2*a,?_⟩
  intro q g hg
  have he := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hg
  have hb := Nat.mul_le_mul_left a he
  apply (((ha q g).view (left_layout q g)).change ?_).mono
  · ring_nf; omega
  · simp only [mul_add,add_mul,two_mul,mul_one]; omega
  · intro x
    change (leftDigits q g).symm (advance _) =
      (leftDigits q g).symm ((assembled q g).symm (Overlap.input (2^q) g x))
    rw [← literal,(assembled q g).symm_apply_apply]

theorem wire_move {e : A ≃ A} (h : Wiring e) :
    Moves e (352*width A) 189 := by
  have u := (Computes.copy A).output h
  have v := (Computes.copy A).output h.symm
  exact (u.asMove v (e.symm_apply_apply)).mono (by omega) le_rfl

theorem output_move :
    ∃ c, ∀ q g : ℕ, g+1 ≤ 2^q → Moves (lastMap q g)
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨a,ha⟩ := accumulate_move
  refine ⟨a+704,?_⟩
  intro q g hg
  have h := (wire_move ((front_layout q g).trans (back_wire q g))).seq (ha q g hg)
  apply (h.change ?_).mono
  · change 352*width (Wide q (g+1) × Row q g)+_ ≤ _
    simp only [width_prod,wide_width,Row,width_array,Fintype.card_fin,width_word]
    ring_nf; omega
  · ring_nf; omega
  · intro x
    change (backwards q (g+1) (Overlap.low (front q g x)) +
      ↑(carry (Overlap.high (front q g x))),Overlap.high (front q g x)) = _
    rw [backwards_eq]
    rfl

theorem factor (q g : ℕ) :
    Overlap.circuit (2^q) g =
      perm (lastMap q g) * ((localLayer (2^q) g).submatrix (front q g) (front q g) *
        perm (first q g)) := by
  ext i j
  rw [circuit_entry,perm_mul,Matrix.mul_apply]
  simp [perm,lastMap,first]

end HexagonV2.Arrange
