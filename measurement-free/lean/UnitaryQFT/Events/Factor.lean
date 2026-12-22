import UnitaryQFT.Events.Sequence

/-! The ordered rectangle test supplies the binomial coefficient. The product of the selected digits supplies the complex weight for that degree. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable section
open scoped Classical

def volume (x : Grid s t) := x.1.val*x.2.val

def pulse (d : ℕ) (u : Sequence p j) (z : Fin j → Grid s t) : ℂ :=
  if allowed d j (report u z) then 1 else 0

def responsesAt (h b : ℕ) (x : Grid s t) (u : Sequence p j) (z : Fin j → Grid s t) :=
  ∏ i, response h b x (u i) (z i)

theorem term_eq (x : Grid s t) (u : Sequence p j) (z : Fin j → Grid s t) :
    pulse d u z * responsesAt h b x u z =
      (if exceptional d u then weight (s+t) h b u * 2^debit (s+t) b u else 0) *
        (if arranged (box x.1 x.2) number z then 1 else 0) := by
  simp only [pulse,allowed_iff,responsesAt,responses,arranged,Function.comp_def]
  by_cases ha : StrictMono (fun i => number (z i)) <;>
    by_cases hb : exceptional d u <;> simp [ha,hb]

theorem term_avg (x : Grid s t) (j : Degree (s+t)) (u : Sequence p j.val) :
    avg (fun z : Fin j.val → Grid s t => pulse d u z * responsesAt h b x u z) =
      effect h b d (volume x) (k:=s+t) ⟨j,u⟩ * 2^debit (s+t) b u := by
  simp only [term_eq,avg_mul]
  have hc : avg (fun z : Fin j.val → Grid s t =>
      if arranged (box x.1 x.2) number z then 1 else 0) = mass (s+t) (volume x) j.val :=
    Strips.probability x.1 x.2 _
  rw [hc,effect]
  split <;> ring

def initial {p : ℕ} (h b d : ℕ) (x : Grid s t) (a : Ticket (s+t)) (r : Report (s+t)) : ℂ :=
  match a with
  | none => center p (s+t) h b d (volume x)/2
  | some j => if allowed d j.val r then 1 else 0

def one (h b d : ℕ) (x : Grid s t) {a : Ticket (s+t)}
    (u : Sequence p (size a)) (z : Fin (size a) → Grid s t) :=
  initial (p:=p) h b d x a (report u z) * responsesAt h b x u z

theorem one_avg (x : Grid s t) (a : Ticket (s+t)) (u : Sequence p (size a)) :
    avg (one h b d x (a:=a) u) =
      localTerm h b d (volume x) (attach p a u) *
        2^Strips.bill b (attach p a u) / 2^skipped a := by
  cases a with
  | none =>
    unfold one
    simp [Lottery.attach,initial,responsesAt,localTerm,Strips.bill,skipped,avg_constant]
  | some j =>
    simp only [skipped,Option.isSome_some,if_true,pow_zero,div_one,Lottery.attach,Strips.bill,amount,
      localTerm]
    exact term_avg _ _ _

end

end Events

end UnitaryQFT.Preprocessing.Wired
