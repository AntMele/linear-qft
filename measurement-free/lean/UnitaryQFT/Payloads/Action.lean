import UnitaryQFT.Payloads.Shifts

/-! The two computed bits control rejection and sign. For an accepted term the argument equals the one used in the sparse expansion. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}

variable (e : Cell J J K ↪ Fin n × Fin k)


noncomputable def act {Y : Type} (F : Y → ℂ) (z : (Bool × Bool) × Y) :=
  if z.1.1 then (0:ℂ) else sign z.1.2 * F z.2

noncomputable def inputTerm (x : Case J O K a n k s) : Term a J J K :=
  (⟨x.1.2.1.val,ZMod.val_lt _⟩,activeSet (positions e x),activeSet (values e x),
    activeSet (marks e x),activeSet (masks e x))

omit [Fintype O] [DecidableEq O] in
theorem input_eq (x : Case J O K a n k s) :
    readTerm e (⟨x.1.2.1.val,ZMod.val_lt _⟩,x.1.2.2) = inputTerm e x := by
  simp [inputTerm,readTerm,recover,positions,values,marks,masks,col,activeSet]

set_option maxHeartbeats 800000 in
omit [Fintype O] [DecidableEq O] in
theorem negative (E : Matrix K J ℤ) (x : Case J O K a n k s)
    (hj : x.1.2.1.val < s) :
    neg E (inputs e x) =
      Classical.choose (sign_unit (plane_dvd (j:=x.1.2.1.val) E (activeSet (positions e x)))
        (activeSet (marks e x)) (activeSet (masks e x)) (Sparse.leading hj x.2.2.2)) := by
  apply sign_inj
  rw [←Classical.choose_spec (sign_unit (plane_dvd E (activeSet (positions e x)))
    (activeSet (marks e x)) (activeSet (masks e x)) (Sparse.leading hj x.2.2.2))]
  rw [← neg_spec,bits_activeSet,bits_activeSet,bits_activeSet,inputs,selectBits_eq _ _ hj]

set_option maxHeartbeats 800000 in
omit [Fintype O] [DecidableEq O] in
theorem correction (E : Matrix K J ℤ) (change : Change J O) (x : Case J O K a n k s)
    (h₁ : x.1.1.1 = true) (h₂ : x.1.1.2 = true) :
    ((switches e E x).2,data e change x) =
    pick E change x.1.2.1.val (activeSet (positions e x)) (activeSet (values e x))
      (activeSet (marks e x)) (activeSet (masks e x)) x.2 := by
  by_cases hj : x.1.2.1.val < s
  · have hh := keep_spec x.1.2.1 hj (activeSet (masks e x)) x.2.2.2
    rw [bits_activeSet] at hh
    simp [switches,enabled,h₁,h₂,hj,data,second,switch,applyChange,third,rowInput,
      hh,pick,negative e E x hj]
  · simp [switches,enabled,h₁,h₂,hj,data,second,switch,third,rowInput,
      clear,pick]


set_option maxHeartbeats 800000 in
theorem evaluate (E : Matrix K J ℤ) (change : Change J O) (F : Payload J O K s → ℂ)
    (x : Selection a n k) (w : Word (rawBits J O K s)) :
    act F (result e E change (x,splitRawShift J O K s w)) =
      value (fun y => evalSign F (payload E change s y w)) (assignedTerm e x) := by
  let z : Case J O K a n k s := (x,splitRawShift J O K s w)
  by_cases h₁ : x.1.1
  · by_cases h₂ : x.1.2
    · have he : assignedTerm e x = some (some (inputTerm e z)) := by
        rw [← input_eq]
        simp [assignedTerm,interpret,h₁,h₂,z]
      rw [he]
      have hrej : (switches e E z).1 = false := by simp [switches,rejected,z,h₂]
      change act F (result e E change z) = evalSign F (payload E change s (some (inputTerm e z)) w)
      rw [act,result,if_neg (by simp [hrej])]
      exact congrArg (evalSign F) (correction e E change z h₁ h₂)
    · simp [assignedTerm,interpret,h₁,h₂,value,act,result,switches,rejected]
  · simp [assignedTerm,interpret,h₁,value,act,result,switches,rejected,enabled,
      evalSign,payload,data,second,switch,third,rowInput,clear]

end Payloads

end UnitaryQFT.Preprocessing.Wired
