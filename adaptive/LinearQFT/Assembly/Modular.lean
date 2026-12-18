import LinearQFT.Assembly.Projection

/-! Addressed additions from data slices or constants. The scratch
register is reset before use and returned to zero after use. -/

namespace LinearQFT.Assembly
open Circuit Resource Finset

def padding : Span := ⟨.padding,0⟩

def pad (p : ℕ) := clear (word padding p) (List.finRange p)

def paddedAdd (p : ℕ) (s : ℕ → Source) (y : Span) :=
  pad p ++ (copy p s padding ++ add p padding y ++ copy p s padding)

def bump (y : Span) {p : ℕ} (z : Word p) :=
  paddedAdd p (fun i => .lit (bit z i)) y

structure Arithmetic (S : Set Wire) (p : ℕ) : Prop where
  mem : carry ∈ S
  pad : Owned S (word padding p)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {x : Frame A}
  {S : Set Wire} {P p : ℕ} {f : A → Word p} {s : ℕ → Source}

theorem Arithmetic.free (h : Arithmetic S p) : carry ∈ S \ Set.range (word padding p) := by
  refine ⟨h.mem,?_⟩
  rintro ⟨i,hi⟩
  have he : Register.padding = Register.carry := congrArg Wire.reg hi
  cases he

theorem Arithmetic.enlarge {T : Set Wire} (h : Arithmetic S p) (ht : S ⊆ T) : Arithmetic T p :=
  ⟨ht h.mem,h.pad.enlarge ht⟩

theorem padded_correct (h : Arithmetic S p) (hf : Projects x f s) (y : Span) :
    Rev S (pair x (word y p)) (fun z => (z.1,z.2+f z.1)) (paddedAdd p s y) := by
  have hc := ((copy_correct (S := S \ Set.range (word padding p)) hf padding).left (word y p)).view
    (View.swapLast _ _ _)
  have ha := (((add_correct p padding y h.free).view (View.comm _ _)).right x).view
    (View.assoc _ _ _)
  have hfull := (hc.seq ha).seq hc
  refine Rev.clean h.pad (Lists.fin p) hfull ?_
  intro z
  change ((z.1,z.2+xorSubset univ (zeros (Word p)) (f z.1)),
    xorSubset univ (xorSubset univ (zeros (Word p)) (f z.1)) (f z.1)) =
    ((z.1,z.2+f z.1),zeros (Word p))
  rw [xorSubset_zero,xorSubset_again]

theorem bump_correct (h : Arithmetic S p) (y : Span) (z : Word p) :
    Rev S (word y p) (fun a => a+z) (bump y z) := by
  have hc := copy_correct (S := S \ Set.range (word padding p))
    (Projects.literal (word y p) z) padding
  have ha := (add_correct p padding y h.free).view (View.comm _ _)
  refine Rev.clean h.pad (Lists.fin p) ((hc.seq ha).seq hc) ?_
  intro a
  change (a+xorSubset univ (zeros (Word p)) z,
    xorSubset univ (xorSubset univ (zeros (Word p)) z) z) = (a+z,zeros (Word p))
  rw [xorSubset_zero,xorSubset_again]

theorem shift_correct (h : Arithmetic S p) (y : Span) (z : Word p) :
    Emit S (word y p) (shift z) (bump y z) := bump_correct h y z

theorem padded_budget (p : ℕ) (s : ℕ → Source) (y : Span) (hp : 3 ≤ P) :
    Budget P (45*p+1) (paddedAdd p s y) := by
  have hc := copy_budget (P := P) p s padding
  exact ((Budget.clear (word padding p) (List.finRange p)).append
    ((hc.append (Budget.add _ _ p hp)).append hc)).enlarge (by rw [List.length_finRange]; omega)

theorem bump_budget (y : Span) (z : Word p) (hp : 3 ≤ P) : Budget P (45*p+1) (bump y z) :=
  padded_budget _ _ _ hp

end LinearQFT.Assembly
