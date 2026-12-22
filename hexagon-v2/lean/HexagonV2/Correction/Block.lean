import HexagonV2.Correction.Select

/-!
# Matrix of one pass before amplification

The workspace starts with the offset windows, test flags and the
normalized superposition of monomials. The oracle contains one call
to the overlapping Fourier layer. We then apply the inverse offset
transforms. All operations in this module are ideal unitaries.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000

local instance seqDec (q r g d : ℕ) : DecidableEq (Taylor.Sequence (Index q r g) d) :=
  inferInstance

variable {d l p : ℕ}

abbrev Core (q g : ℕ) := ZMod ((2^q)^(g+1))
abbrev Choices (q r g d : ℕ) := Option (Taylor.Sequence (Index q r g) d)
abbrev Work (q r g d : ℕ) := ((Data q g × Flags) × Flags) × Choices q r g d

def start (q r g d : ℕ) : Op (Core q g) (Work q r g d) :=
  (tests q r g).embedding d (false,false) * Overlap.attach g (window (2^q) (2^r))

def uncompute (q r g d : ℕ) : Sq (Work q r g d) :=
  (liftData (forward (2^q) g) Flags (Index q r g) d)ᴴ

def onePass (q r g d : ℕ) : Sq (Work q r g d) :=
  uncompute q r g d * (tests q r g).oracle d (markOffsets q r g)

def forget (q r g d : ℕ) : Process (Work q r g d) (Core q g) :=
  (readRight _ _).seq ((readRight _ _).seq ((readRight _ _).seq (readRight _ _)))

theorem adjoint {A : Type} [Fintype A] [DecidableEq A] {U : Sq A} (h : IsIso U) :
    IsIso Uᴴ := by
  apply isIso_gram
  rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mpr h.gram]

theorem onePass_iso (q r g d : ℕ) : IsIso (onePass q r g d) :=
  (adjoint (liftData_iso (forward_iso _ _) _)).mul
    ((tests _ _ _).oracle_iso _ (restricted_iso circuit_iso _ _))

theorem start_iso (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q) (d : ℕ) :
    IsIso (start q r g d) :=
  ((tests _ _ _).embedding_iso _ _ (small hl hg hq)).mul
    (prep_iso g (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem start_discards (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q) (d : ℕ) :
    Discards (start q r g d) (forget q r g d) := by
  have hw : 2^r ≤ (2:ℕ)^q := Nat.pow_le_pow_right (by decide) (by omega)
  have he := offsets_len g (window_gram (by positivity) hw)
  have hh : Discards (Overlap.attach g (window (2^q) (2^r))) (readRight _ _) := by
    refine ⟨readRight_tp,fun X => ?_⟩
    change (readRight _ _).act (appendKet _ (offsets _ _) * _ * (appendKet _ (offsets _ _))ᴴ) = _
    rw [append_act,discard_right _ he]
  have hc := ((tests q r g).total_weight d (small hl hg hq))
  simp only [start,BitTests.embedding,flagInit,appendWork,init,Matrix.mul_assoc]
  exact ((hh.append (len_basis (false,false))).append (len_basis (false,false))).append
    (choices_len hc)

theorem onePass_block (q r g d : ℕ) :
    zeroBlock (start q r g d) (onePass q r g d) = raw q r g d := by
  have he : (start q r g d)ᴴ * uncompute q r g d =
      (Overlap.attach g (transformed (2^q) (2^r)))ᴴ *
      ((tests q r g).embedding d (false,false))ᴴ := by
    rw [uncompute,← conjTranspose_mul,start,← Matrix.mul_assoc,commute_embedding,
      Matrix.mul_assoc,forward_offsets,conjTranspose_mul]
  have hz := (tests q r g).oracle_block d (false,false) (markOffsets q r g)
  rw [markOffsets_zero] at hz
  rw [zeroBlock,onePass,← Matrix.mul_assoc,he,start,raw,compress,polynomial,← hz,zeroBlock]
  simp only [Matrix.mul_assoc]

theorem onePass_error (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q)
    (hd : p+1 ≤ 90*l*(d+1)) :
    ‖zeroBlock (start q r g d) (onePass q r g d) -
      (Overlap.scalar (2^q) g (2^r) : ℂ) • fourier ((2^q)^(g+1))‖ ≤ 1/(2:ℝ)^p := by
  rw [onePass_block]
  exact raw_error hl hg hq hd

end HexagonV2.Correction
