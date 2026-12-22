import HexagonV2.Checks.Probe
import LinearQFT.Fourier.Digits

/-!
# Testing Fourier labels without changing them

After the shared subtraction the data keep their Fourier label z,
and the probes hold independent Fourier states with labels E z.
Each probe has its own local work register.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

abbrev ListWord (I : Type) (s : ℕ) := I → Word s

def transform (I : Type) [Fintype I] (s : ℕ) : Sq (ListWord I s) :=
  LinearQFT.parallel (fun _ : I => qft s)

theorem transform_iso [DecidableEq I] : IsIso (transform I s) :=
  LinearQFT.parallel_iso (fun _ => qft_iso _)

theorem transform_entry (x z : ListWord I s) :
    transform I s x z = (∏ _ : I, sc s) * χ (z ⬝ᵥ x) := by
  simp only [transform,LinearQFT.parallel,of_apply,qft_apply,prod_mul_distrib,dotProduct,χ_sum]

theorem encoded_phase (E : Matrix J I ℤ) (z : ListWord I s) (v : ListWord J s) :
    z ⬝ᵥ encode Eᵀ v = encode E z ⬝ᵥ v := by
  unfold encode
  rw [Matrix.transpose_map, dotProduct_mulVec,vecMul_transpose]

variable {B : Type} [DecidableEq B]

abbrev Probes (J : Type) (s : ℕ) (B : Type) := J → Word s × B

def testState (b : B) (v : Word s) : Ket (Word s × B) :=
  fun p => qft s p.1 v * basis b p.2

def kick (E : Matrix J I ℤ) (s : ℕ) (B : Type) :
    Equiv.Perm (ListWord I s × Probes J s B) where
  toFun := fun p => (p.1 - encode Eᵀ (fun j => (p.2 j).1), p.2)
  invFun := fun p => (p.1 + encode Eᵀ (fun j => (p.2 j).1), p.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

omit [DecidableEq B] in
theorem kick_phase (E : Matrix J I ℤ) (x z : ListWord I s) (v : ListWord J s) :
    transform I s (x + encode Eᵀ v) z * (∏ _ : J, sc s) =
      transform I s x z * transform J s v (encode E z) := by
  rw [transform_entry,transform_entry,transform_entry,dotProduct_add,encoded_phase,χ_add]
  ring

variable [DecidableEq I] [DecidableEq J] [Fintype B]

def spread (E : Matrix J I ℤ) (s : ℕ) (b : B) :=
  perm (kick E s B) *
    appendKet (ListWord I s) (bundle (fun _ : J => testState (s:=s) b 0))

theorem spread_entries (E : Matrix J I ℤ) (b : B) (x z : ListWord I s) (v : Probes J s B) :
    (spread E s b * transform I s) (x,v) z =
      transform I s x z * bundle (fun j => testState b (encode E z j)) v := by
  rw [spread,Matrix.mul_assoc,perm_mul]
  let w : J → Word s := fun j => (v j).1
  have he (u : J → Word s) :
      bundle (fun j => testState b (u j)) v =
        transform J s w u * ∏ j, basis b (v j).2 := by
    simp only [bundle,testState,prod_mul_distrib,transform,LinearQFT.parallel,w,of_apply]
  have h₀ : transform J s w 0 = ∏ _ : J, sc s := by simp [transform_entry]
  change (appendKet (ListWord I s) (bundle (fun _ : J => testState (s:=s) b 0)) * transform I s) (x + encode Eᵀ w,v) z = _
  rw [Matrix.mul_apply]
  simp only [appendKet,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  rw [he (fun _ => 0), he (encode E z)]
  change transform J s w 0 * _ * _ = _
  rw [h₀,mul_comm _ (transform I s _ z),← mul_assoc,kick_phase,mul_assoc]

end HexagonV2.Checks
