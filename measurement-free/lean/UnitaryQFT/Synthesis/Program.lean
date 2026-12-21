import UnitaryQFT.Synthesis.Systems

/-! A gate count for the signed average obtained from local gates and
two reversible selection circuits. The constants for the encoders are
independent of the word size. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {I R O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] {α η : ℝ} {a s d C k l q t g : ℕ}
  {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ} {A : Matrix O (Group R) ℤ}

def workBound (C d g l : ℕ) := (100020+3*g)*capacity C d + 5*l

def Selected (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ)
    (A : Matrix O (Group R) ℤ) (f : Pair s → ℂ) (t cost : ℕ) :=
  ∃ m ≤ cost, ∀ b : ℕ, Decoded m cost cost (LocalWork I (Groups R) K s (Word b))
    (sample G H (allGroups A) (nextMap R O) E f)
    (fun x => batch t G H (randomMap (allGroups A) (nextMap R O)) E (occupied A) f x x)

private theorem combine {X Y B : Type} [Reg X] [Reg Y] [Reg B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    {F : Y → X → ℂ} {f : X → ℂ} {m l : ℕ} (h : Decoded m l m B F f) :
    Decoded m (max l m) (max l m) B F f := by
  obtain ⟨p,hp,h₁,h₂⟩ := h
  exact ⟨p,hp,h₁.mono (le_max_left _ _) (le_max_right _ _),
    h₂.mono (le_max_left _ _) (le_max_right _ _)⟩

/-- A finite fallback for checking the matrix identity. Its cost
is exponential in the selector width. -/
theorem finite_selection (hc : CodesFor α η C d k G H E A)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1) :
    ∃ c, Selected G H E A f (len I α k) c := by
  obtain ⟨_,hrare,_⟩ := system_properties hc hs hr (le_refl s)
  let m := selectorBits s (Groups R) (ThreeRows O) K
  let c := listCost m (width (Payload (Groups R) (ThreeRows O) K s))
  refine ⟨max c m,m,le_max_right _ _,fun b => ?_⟩
  exact combine (batch_decoder_table (B:=Word b) (G:=G) (H:=H) (E:=E) (occupied A) hrare hf)

theorem grouped_batch (hc : CodesFor α η C d k G H E A)
    (hs : 1 ≤ s) {f : Pair s → ℂ}
    (hu : Compiles (diagonal f) (g*s))
    (hr : Selected G H E A f (len I α k) (l*Fintype.card I*s)) :
    Compiles (batch (len I α k) G H (randomMap (allGroups A) (nextMap R O)) E (occupied A) f)
      (workBound C d g l * Fintype.card I * s) := by
  obtain ⟨hb,ho,hma,hmb⟩ := capacities hc
  have hc' : Codes α C G H E := hc.1
  obtain ⟨m,hm,hdec⟩ := hr
  have hi := hc'.input_size.trans hb
  have hw := compile_batch hi (hc'.groups_size.trans hb) ho (hc'.extra_size.trans hb)
    hs (le_trans Fintype.card_pos hi) (hc'.group_cost.mono hb) (hc'.extra_cost.mono hb)
    hma hmb (occupied A) hm hdec hu
  exact hw.mono (by unfold workBound; exact le_of_eq (by ring))

/-- The subword phase must be synthesized at a fixed exponential rate. -/
def LocalProducts (g : ℕ) :=
  ∀ s : ℕ, 1 ≤ s → ∃ f : Pair s → ℂ,
    (∀ y, f (0,y) = 1) ∧ (∀ b, ‖f b‖ ≤ 1) ∧
    (∀ b, ‖f b - 1‖ ≤ 1/(2:ℝ)^(16*s)) ∧ Compiles (Matrix.diagonal (Batch.localGate f)) (g*s)

end UnitaryQFT.Encoding
