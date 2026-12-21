import LinearQFT.Quantum.Wiring
import LinearQFT.Quantum.Gram
import LinearQFT.Quantum.Diamond

/-! Joint error bounds with a shared work register (Appendix A).
The comparison is only imposed on the image of J. The actual work qubits
need not be clean between two consecutive calls. -/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {d e : ℝ}

theorem chain {X Y Z : Op A B} (h : Near X Y d) (k : Near Y Z e) :
    Near X Z (d + e) := by
  intro x
  rw [sub_mulVec, add_mul]
  exact (len_sub_triangle _ (Y *ᵥ x) _).trans (add_le_add (h.apply x) (k.apply x))

theorem reverse_near {X Y : Op A B} (h : Near X Y d) : Near Y X d := by
  intro x
  rw [← neg_sub, neg_mulVec, show len (-(X - Y).mulVec x) = len ((X - Y).mulVec x) by
    simp [len]]
  exact h x

theorem post {X Y : Op A B} {U : Op B C} (hU : IsIso U) (h : Near X Y d) :
    Near (U * X) (U * Y) d := by
  intro x
  rw [← Matrix.mul_sub, ← mulVec_mulVec, hU]
  exact h x

theorem pre {X Y : Op B C} {V : Op A B} (hV : IsIso V) (h : Near X Y d) :
    Near (X * V) (Y * V) d := by
  intro x
  rw [← Matrix.sub_mul, ← mulVec_mulVec]
  simpa only [hV x] using h (V *ᵥ x)

theorem joint_step {J : Op A B} {U V : Sq A} {W T : Sq B}
    (hT : IsIso T) (hU : IsIso U) (h : Near (W * J) (J * U) d)
    (k : Near (T * J) (J * V) e) :
    Near (T * W * J) (J * (V * U)) (d + e) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J]
  apply chain (post hT h)
  rw [← Matrix.mul_assoc]
  exact pre hU k

variable [DecidableEq A] [DecidableEq B]

theorem adj_iso {U : Sq A} (h : IsIso U) : IsIso Uᴴ := by
  apply isIso_gram
  rw [conjTranspose_conjTranspose]
  exact Matrix.mul_eq_one_comm.mp h.gram

theorem joint_inverse {J : Op A B} {U : Sq A} {W : Sq B}
    (hW : IsIso W) (hU : IsIso U) (h : Near (W * J) (J * U) d) :
    Near (Wᴴ * J) (J * Uᴴ) d := by
  have hh := reverse_near (pre (adj_iso hU) (post (adj_iso hW) h))
  rw [← Matrix.mul_assoc Wᴴ W, hW.gram, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc J, Matrix.mul_eq_one_comm.mp hU.gram,
    Matrix.mul_one] at hh
  exact hh

/-- Embed the input by initializing the work register in a fixed basis state. -/
def init (A : Type) [DecidableEq A] (z : B) : Op A (A × B) := appendKet A (basis z)

theorem init_iso (z : B) : IsIso (init A z) := append_iso (len_basis z)

/-- The data channel after discarding all work qubits. -/
def reduced (W : Sq (A × B)) (z : B) : Process A A :=
  (Process.single (W * init A z)).seq (readRight A B)

theorem joint_diamond {W : Sq (A × B)} {U : Sq A} {z : B}
    (hW : IsIso W) (hU : IsIso U) (hd : 0 ≤ d)
    (h : Near (W * init A z) (init A z * U) d) :
    Process.diamond (reduced W z) (Process.single U) ≤ 2 * d := by
  have hw := hW.mul (init_iso z)
  have hu := (init_iso z).mul hU
  apply (Process.diamond_le ((Process.TP.single hw).seq readRight_tp)
    (Process.TP.single hU) _).mpr
  have h' := (Process.DiamondLE.unitaries hw hu h hd).seq
    (Process.DiamondLE.refl (readRight A B)) (Process.TP.single hw) readRight_tp
  rw [add_zero] at h'
  refine h'.change (fun _ => rfl) ?_
  intro X
  rw [Process.seq_act, Process.single_act, Process.single_act, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (init A z) U, Matrix.mul_assoc (init A z),
    init, append_act, discard_right _ (len_basis z)]

end UnitaryQFT
