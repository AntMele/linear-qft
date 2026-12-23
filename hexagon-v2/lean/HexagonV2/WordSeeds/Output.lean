import HexagonV2.WordSeeds.Transform

/-!
# From the calibrated zero block to the physical list

The error in the square of the norm of the joint output is at most
twice the error of the zero block. We reserve twice the requested
number of bits plus ten before compiling the gates.
-/

namespace HexagonV2.WordSeeds
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Twirl
open Bootstrap Calibration
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {w a b c C D F g i j k l m n p q r s t u : ℕ}

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 1000000

/-- The gate count and the accuracy are properties of the same output list. -/
structure Certified (v : Listing.Source s) (g l : ℕ) : Prop where
  width : v.workBits ≤ g
  gates : v.gates.length ≤ g
  joint : ‖run v.gates * loadWith (plainWires s) v.workBits -
    loadWith (plainWires s) v.workBits * qft s‖ ≤ 1/(2:ℝ)^l/2

namespace Certified

variable {v : Listing.Source s}

theorem depth (h : Certified v g l) : Scheduled v.gates g := serial _ h.gates

theorem near (h : Certified v g l) :
    Near (Checks.wordUnit v.gates * init (Word s) (0 : Word v.workBits))
      (init (Word s) (0 : Word v.workBits) * qft s) (1/(2:ℝ)^l/2) :=
  (operator_error_iff _ _ (by positivity)).mpr
    (physical_joint (plainWires s) v.gates (by positivity) h.joint)

theorem spec (h : Certified v g l) (hg : g ≤ C*s) (hk : k ≤ l) : v.Spec C k := by
  refine ⟨h.width.trans hg,h.gates.trans hg,?_⟩
  rw [Listing.line_eq]
  exact Near.mono ((operator_error_iff _ _ (by positivity)).mpr h.joint)
    ((div_le_self (by positivity) (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)))

theorem mono (h : Certified v g l) (hg : g ≤ b) : Certified v b l :=
  ⟨h.width.trans hg,h.gates.trans hg,h.joint⟩

end Certified

def asList (u : Circuit (Word s)) : Listing.Source s :=
  ⟨u.aux,Wired.compile u (wordOrder s)⟩

theorem precision (ht : 2*l+10 ≤ t) :
    2 * (76/(2:ℝ)^t) ≤ (1/2^l/2)^2 := by
  have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  calc
    _ ≤ 2 * (76/(2:ℝ)^(2*l+10)) := by gcongr
    _ ≤ _ := by
      rw [pow_add,mul_comm 2 l,pow_mul]
      field_simp
      norm_num

theorem certify {u : Circuit (Word s)} (h : Size u g)
    (hu : Layer.Close u (qft s) (76/(2:ℝ)^t)) (ht : 2*l+10 ≤ t) :
    Certified (asList u) g l := by
  obtain ⟨X,hX,he⟩ := hu
  let e := plainWires s
  refine ⟨h.space,h.compile e,?_⟩
  have hb := joint_sq_le (loadWith_iso e u.aux) (run_iso (Wired.compile u e)) (qft_iso s)
  rw [Physical.list_block,hX.compile e] at hb
  exact le_of_sq_le_sq (hb.trans ((mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)).trans (precision ht))) (by positivity)

theorem word_correct {X : ProductList} {v : Listing.Source s}
    (hX : X.Fits t C) (hv : Bootstrap.Fits D v)
    (hs : 3 ≤ s) (he : 2 ∣ s) (hw : s ≤ t) (ht : 2*l+10 ≤ t) :
    Certified (asList (wordCircuit X v t)) (costFactor C D*t) l :=
  certify (wordCircuit_size hX hv hw (by omega))
    (wordCircuit_close hX hv hs he (by omega) hw) ht

end HexagonV2.WordSeeds
