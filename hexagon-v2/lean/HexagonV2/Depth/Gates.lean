import HexagonV2.Depth.Local
import UnitaryQFT.Precision.Probe

/-! # The matrix semantics respect the physical supports. -/
noncomputable section
namespace HexagonV2
open Matrix UnitaryQFT.Preprocessing UnitaryQFT.Precision
open LinearQFT (Sq)

variable {w : ℕ}

theorem diagonal_support {S : Finset (Fin w)} {f : Bits w → ℂ}
    (h : ∀ b : Bits w, (∀ i ∈ S, b i = false) → ∀ x, f (mix b x) = f x) :
    Supported S (diagonal f) := by
  constructor
  · intro x y he i _
    by_cases hxy : x = y
    · rw [hxy]
    · simp [hxy] at he
  · intro b hb x y
    have hi : Function.Injective (mix b) := by
      have hh : Function.Involutive (mix b) := by intro x; funext i; simp
      exact hh.injective
    simp only [diagonal_apply,hi.eq_iff,h b hb]

private theorem mixed_update (b y : Bits w) (i : Fin w) (v : Bool) :
    mix b (Function.update y i v) = Function.update (mix b y) i (b i ^^ v) := by
  funext j
  by_cases he : j = i
  · subst j; simp
  · simp [he]

private theorem mix_inj (b : Bits w) : Function.Injective (mix b) := by
  have hh : Function.Involutive (mix b) := by intro x; funext i; simp
  exact hh.injective

theorem gate_support (g : Gate w) : Supported (touches g) g.matrix := by
  cases g with
  | T i =>
    apply diagonal_support
    intro b hb x
    simp [hb i (by simp [touches])]
  | H i =>
    constructor
    · intro x y h j hj
      have ne : j ≠ i := by simpa [touches] using hj
      simp only [Gate.matrix,of_apply] at h
      split at h
      · rename_i he
        exact (congrFun he _).trans (Function.update_of_ne ne _ _)
      · exact (h rfl).elim
    · intro b hb x y
      have hi := hb i (by simp [touches])
      have hue := mixed_update b y i (x i)
      rw [hi,Bool.false_xor] at hue
      simp only [Gate.matrix,of_apply,mix_apply,hi,Bool.false_xor,← hue,(mix_inj b).eq_iff]
  | CNOT i j hij =>
    constructor
    · intro x y h k hk
      have ne : k ≠ j := by intro he; simp [he,touches] at hk
      simp only [Gate.matrix,of_apply] at h
      split at h
      · rename_i he
        exact (congrFun he _).trans (Function.update_of_ne ne _ _)
      · exact (h rfl).elim
    · intro b hb x y
      have hi := hb i (by simp [touches])
      have hj := hb j (by simp [touches])
      have hue := mixed_update b y j (y j ^^ y i)
      rw [hj,Bool.false_xor] at hue
      simp only [Gate.matrix,of_apply,mix_apply,hi,hj,Bool.false_xor,← hue,(mix_inj b).eq_iff]

/-- The arithmetic precision test acts on just one output bit. -/
def probeAt (i : Fin w) : Sq (Bits w) :=
  Matrix.of fun x y => if x = toggle i y then coeff (y i) else 0

theorem probe_support (i : Fin w) : Supported {i} (probeAt i) := by
  constructor
  · intro x y h j hj
    have hj' : j ≠ i := by simpa using hj
    simp only [probeAt,of_apply] at h
    split at h
    · rename_i he; rw [he,toggle_other hj']
    · exact (h rfl).elim
  · intro b hb x y
    have hi := hb i (by simp)
    simp only [probeAt,of_apply,← mix_toggle,(mix_inj b).eq_iff,mix_apply,hi,Bool.false_xor]

end HexagonV2
