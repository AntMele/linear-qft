import UnitaryQFT.Lottery.Budget

/-! A returned report records the order of the points and whether any sample used a long digit. Its two status bits give the two predicates for one factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def liftPoint (z : Fin j → Grid s t) (i : ℕ) : Word (s+t) :=
  if hi : i < j then joinWord (z ⟨i,hi⟩).1 (z ⟨i,hi⟩).2 else 0

def liftFlag (u : Sequence p j) (i : ℕ) : Bool :=
  if hi : i < j then (u ⟨i,hi⟩).isSome else false

def report (u : Sequence p j) (z : Fin j → Grid s t) :=
  summary (liftPoint z) (liftFlag u) j

theorem ordered (u : Sequence p j) (z : Fin j → Grid s t) :
    (report u z).2.2.1 = false ↔ StrictMono (fun i => number (z i)) := by
  rw [report,sorted]
  constructor
  · intro hm i l hi
    have := hm l l.isLt i hi
    simpa [liftPoint,i.isLt,l.isLt,number] using this
  · intro hm l hl i hi
    have hi' := hi.trans hl
    simpa [liftPoint,hl,hi',number] using hm (show (⟨i,hi'⟩:Fin j) < ⟨l,hl⟩ from hi)

theorem nonempty (u : Sequence p j) (z : Fin j → Grid s t) :
    (report u z).2.2.2 = true ↔ u ≠ fun _ => none := by
  rw [report,any_long]
  constructor
  · rintro ⟨i,hi,he⟩ rfl
    simp [liftFlag,hi] at he
  · intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine ⟨i,i.isLt,?_⟩
    simp [liftFlag,i.isLt]
    cases hu : u i <;> simp [hu] at hi ⊢

def allowed (d j : ℕ) (r : Report k) : Bool :=
  !r.2.2.1 && (decide (d ≤ j) || r.2.2.2)

theorem allowed_iff (u : Sequence p j) (z : Fin j → Grid s t) :
    allowed d j (report u z) = true ↔ StrictMono (fun i => number (z i)) ∧ exceptional d u := by
  simp [allowed,ordered,nonempty,exceptional]

theorem inside_iff (x z : Grid s t) :
    inside x z = true ↔ z ∈ box x.1 x.2 := by
  simp [inside,Strips.box,Strips.interval]

noncomputable def token (k h b : ℕ) (x : Pick p) : ℂ :=
  match x with
  | none => base p k h b
  | some v => if present (prepare (k+h) p).out.correction (2^p) v.1 v.2.val then
      Complex.I^(exponent v.1) else 0

theorem token_eq (x : Pick p) :
    token k h b x = atom k h b x * 2^price k b x := by
  cases x with
  | none => simp [token,atom,Strips.price]
  | some v =>
    simp only [token,atom,Strips.price,Digits.contribution,pow_add]
    split <;> field_simp
    simp

noncomputable def response (h b : ℕ) (x : Grid s t) (u : Pick p) (z : Grid s t) :=
  if inside x z then token (s+t) h b u else 0

theorem responses (x : Grid s t) (u : Sequence p j) (z : Fin j → Grid s t) :
    (∏ i, response h b x (u i) (z i)) =
      if ∀ i, z i ∈ box x.1 x.2 then weight (s+t) h b u * 2^debit (s+t) b u else 0 := by
  simp only [response,Fintype.prod_ite_zero,inside_iff,token_eq,prod_mul_distrib,
    prod_pow_eq_pow_sum,weight,debit]

end Events

end UnitaryQFT.Preprocessing.Wired
