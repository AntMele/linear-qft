import LinearQFT.Assembly.Modular

/-! Rotations from measured or sampled words. Computing the numerator
for bit j is left shift by j followed by truncation modulo 2^p. -/

namespace LinearQFT.Assembly
open Circuit Resource

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {x : Frame A}
  {S : Set Wire} {P p : ℕ} {f : A → Word p} {s : ℕ → Source}

def rotateSource (a : Source) (z : Word p) : Tape :=
  match a with
  | .lit _ => []
  | .wire w => [turn w z]

def gradientTape (s : ℕ → Source) (z : Word p) : Tape :=
  (List.finRange p).flatMap fun i : Fin p => rotateSource (s i) (z * 2^i.val)

def clockTape (y : Span) (z : Word p) : Tape := gradientTape (Slice.get ⟨y,p,0⟩) z

def repair (y : Span) (l : Label p) : Tape :=
  clockTape y (-l.1) ++ bump y (-l.2)

def randomizeTape (x y : Span) (z : Pair p) : Tape :=
  clockTape y z.1 ++ bump x z.1 ++ bump y z.2 ++ clockTape x z.2

theorem shift_numerator (z : Word p) (j : ℕ) :
    (z * 2^j).val = (z.val <<< j) % 2^p := by
  rw [Nat.shiftLeft_eq,← ZMod.val_natCast]
  simp

theorem rotate_source_correct (h : Projects x f s) (hz : f (zeros A) = 0)
    (j : Fin p) (z : Word p) :
    Diag S x (fun a => if bit (f a) j then χ z else 1) (rotateSource (s j) z) := by
  have hh := h j
  cases he : s j with
  | lit b =>
    rw [he] at hh
    have H := hh (zeros A)
    simp only [hz,bit_zero] at H
    subst b
    apply Diag.trivial.change
    intro a; rw [show bit (f a) j = false from hh a]; rfl
  | wire w =>
    rw [he] at hh
    obtain ⟨i,rfl,hi⟩ := hh
    apply (Diag.wire _ i z).change
    intro a; rw [show bit (f a) j = _ from hi a]

theorem gradient_correct (h : Projects x f s) (hz : f (zeros A) = 0) (z : Word p) :
    Diag S x (fun a => χ (z*f a)) (gradientTape s z) := by
  have hh := Diag.all (List.finRange p) (Lists.fin p)
    (fun i : Fin p => fun a => if bit (f a) i then χ (z * 2^i.val) else 1)
    (fun i => rotateSource (s i) (z * 2^i.val))
    (fun i => rotate_source_correct (S := S) h hz i _)
  apply hh.change
  intro a
  simpa only [ZMod.natCast_zmod_val] using (gradient z (f a)).symm

theorem clock_correct (y : Span) (z : Word p) :
    Emit S (word y p) (clock z) (clockTape y z) :=
  (gradient_correct (Projects.self y p) (zeros_word p) z).emit

theorem repair_correct (h : Arithmetic S p) (x y : Span) (l : Label p) :
    Emit S (words x y p) (correct l) (repair y l) :=
  ((clock_correct y (-l.1)).seq (shift_correct h y (-l.2))).right _

theorem randomize_correct (h : Arithmetic S p) (x y : Span) (z : Pair p) :
    Emit S (words x y p) (randomize z) (randomizeTape x y z) :=
  ((((clock_correct y z.1).right (word x p)).seq ((shift_correct h x z.1).left _)).seq
    ((shift_correct h y z.2).right _)).seq ((clock_correct x z.2).left _)

theorem gradient_budget (s : ℕ → Source) (z : Word p) (hp : p ≤ P) :
    Budget P p (gradientTape s z) := by
  have hh (i : Fin p) (_ : i ∈ List.finRange p) :
      Budget P 1 (rotateSource (s i) (z * 2^i.val)) := by
    cases s i
    · exact Budget.nil.enlarge (by decide)
    · exact Budget.single hp
  simpa only [gradientTape,List.length_finRange,Nat.mul_one] using Budget.loop hh

theorem clock_budget (y : Span) (z : Word p) (hp : p ≤ P) : Budget P p (clockTape y z) :=
  gradient_budget _ _ hp

theorem repair_budget (y : Span) (l : Label p) (hp : p ≤ P) (h3 : 3 ≤ P) :
    Budget P (46*p+1) (repair y l) :=
  ((clock_budget _ _ hp).append (bump_budget _ _ h3)).enlarge (by omega)

theorem randomize_budget (x y : Span) (z : Pair p) (hp : p ≤ P) (h3 : 3 ≤ P) :
    Budget P (92*p+2) (randomizeTape x y z) :=
  ((((clock_budget _ _ hp).append (bump_budget _ z.1 h3)).append (bump_budget _ z.2 h3)).append
    (clock_budget _ _ hp)).enlarge (by omega)

end LinearQFT.Assembly
