import HexagonV2.Twice.Clean

/-!
# A uniform check for each proposed label

The interface records the initialized workspace and the actual
unitaries. We instantiate it with the coherent list test.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

structure Test (A W : Type) where
  start : W
  unitary : A → Sq (A × W)

def Test.sound (T : Test A W) (F : Sq A) (η : ℝ) : Prop :=
  ∀ y, IsIso (T.unitary y) ∧
    ‖zeroBlock (init A T.start) (T.unitary y) - projector F y‖ ≤ η

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {s t : ℕ}

abbrev TestWork (J : Type) (s : ℕ) (B : Type) := Probes J s B × Bool

def fromProbes (E : Matrix J I ℤ) (t : ℕ) (b : B) (U : Sq (Word s × B)) :
    Test (ListWord I s) (TestWork J s B) where
  start := ((fun _ => (0,b)),false)
  unitary y := reorder (Equiv.prodAssoc _ _ _).symm (check E t b U y)

theorem fromProbes_block (E : Matrix J I ℤ) (t : ℕ) (b : B)
    (U : Sq (Word s × B)) (z : ListWord I s) :
    zeroBlock (init (ListWord I s) (fromProbes E t b U).start) ((fromProbes E t b U).unitary z) =
    zeroBlock (checkInit I J s b) (check E t b U z) := by
  let V := check E t b U z
  let d := fun _ : J => ((0 : Word s),b)
  have he : zeroBlock (checkInit I J s b) V =
      zeroBlock (init (ListWord I s) d) (zeroBlock (init _ false) V) := by
    simp only [zeroBlock,checkInit,setup,conjTranspose_mul,Matrix.mul_assoc,d]
  rw [he]
  ext x y
  rw [Taylor.init_entry,Taylor.init_entry,Taylor.init_entry]
  exact reorder_entry _ _ _ _

theorem fromProbes_sound {E : Matrix J I ℤ} {b : B} {U : Sq (Word s × B)}
    (hu : IsIso U) (hp : 0 ≤ η) (h : Accurate E t b U η) :
    (fromProbes E t b U).sound (transform I s) η := by
  intro y
  refine ⟨reorder_iso _ (check_iso E b hu y),?_⟩
  rw [fromProbes_block]
  exact check_norm hu hp h y

theorem clean_bound {T : Test A W} {F : Sq A} (h : T.sound F η) (b : B) (x : A) :
    ‖zeroBlock (init (A × B) (T.start,false)) (clean (T.unitary x) b) -
      init A b * projector F x * (init A b)ᴴ‖ ≤ η := by
  rw [clean_block,← Matrix.sub_mul,← Matrix.mul_sub]
  have hi := iso_op_le (init_iso (A:=A) b)
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans ((l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hi).trans (h x).2))

end HexagonV2.Twice
