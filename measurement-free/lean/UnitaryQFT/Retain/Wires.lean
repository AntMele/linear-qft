import UnitaryQFT.Banks.Generate

/-! For each output word we keep one full product and one product with the high half of the adjacent input word. Wiring them into one argument combines the two phases. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Retain

open Twirl Layer Outer Calibration Words Shifts
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


def concatenate (q : ℕ) : Read (Word q × Word q) (Word (2*q)) :=
  fun i => Sum.inr ((Words.inputPins q q).symm (finCongr (two_mul q) i))

theorem concatenate_ok (q : ℕ) :
    Reads (concatenate q) (fun z => castWord (two_mul q).symm (joinEquiv q q z)) := by
  intro z i
  have hh := Words.input_bits z ((Words.inputPins q q).symm (finCongr (two_mul q) i))
  rw [Equiv.apply_symm_apply,at_word,bit] at hh
  rw [at_word,bit,castWord_val]
  exact hh

def neighborPins (q r j : ℕ) : Read (Word (q*r)) (Word q) :=
  if j+1 < r then Wide.pins (q*r) q q (r-1-(j+1)) 0 else blankRead

theorem neighbor_ok (q r j : ℕ) : Reads (neighborPins q r j) (neighbor q r j) := by
  unfold neighborPins neighbor
  by_cases h : j+1 < r
  · simp only [if_pos h]
    exact Wide.reads_part _ _ _
  · simp only [if_neg h]
    simpa only [zeros_word] using reads_blank (Word (q*r)) (Word q)

def first (q r j : ℕ) : Read (Word (q*r)) (Word (2*q)) :=
  access (bothReads (Wide.pins (q*r) q q (r-1-j) 0)
    (access (neighborPins q r j) (Banks.upper q))) (concatenate q)

def second (q r j : ℕ) : Read (Word (q*r)) (Word (2*q)) :=
  access (Wide.pins (q*r) q q j 0) (Order.resize q (2*q))

theorem first_ok (q r j : ℕ) : Reads (first q r j) (firstArg q r j) :=
  (concatenate_ok q).comp ((Wide.reads_part _ _ _).both
    ((Banks.upper_ok q).comp (neighbor_ok q r j)))

theorem second_ok (q r j : ℕ) : Reads (second q r j) (secondArg q r j) :=
  (Order.widened _ _).comp (Wide.reads_part _ _ _)

def feed (q r : ℕ) : Read (Shift (q*r)) (Args q r) :=
  bothReads (access leftRead (arrayRead fun i => first q r i.val))
    (access rightRead (arrayRead fun i => second q r i.val))

theorem feed_ok (q r : ℕ) : Reads (feed q r) (arguments q r) :=
  by
    rintro z (⟨j,i⟩|⟨j,i⟩)
    · exact ((first_ok q r j.val).comp (reads_left (Word (q*r)) (Word (q*r)))) z i
    · exact ((second_ok q r j.val).comp (reads_right (Word (q*r)) (Word (q*r)))) z i

abbrev Products (q r : ℕ) (d : ℝ) (g : ℕ) :=
  Wide.Net (Batch.ideal (I:=Fin r) (s:=2*q)) d g

def retained (v : Products q r d g) : Circuit (Shift (q*r)) :=
  pullList (Wide.batchPins r (2*q)) (feed q r) v.circuit

theorem size (v : Products q r d g) :
    Size (retained v) (g+196*(q*r)) := by
  refine (pullList_size v.cost _ _).mono ?_
  simp only [Index.fin]
  exact le_of_eq (by ring)

theorem correct (hq : q/2+q/2 = q) (v : Products q r d g) :
    Close (retained v) (phasePair (near q r)) d := by
  have he := (Wide.Net.pull v (Wide.batchPins _ _) _ (feed_ok q r)).works
  simp_rw [arguments_ideal hq] at he
  exact of_diagonal he

end Retain

end UnitaryQFT.Preprocessing.Wired
