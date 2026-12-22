import HexagonV2.Fields.Base

/-!
# Validating product labels

The test checks the word's group, the two position bounds and the
special right endpoint of a sign term. Only live products are
required to pass.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def permittedRight (z : Bool × Bool × Bool × Bool × Bool) :=
  if z.1 then (if z.2.1 then z.2.2.1 else z.2.2.2.1) else z.2.2.2.2

private def legalRight (q t : ℕ) (d : Item p) : Prop :=
  if hi d then (if neg d then right d = t else right d < t) else right d < q

private theorem right_cost :
    ∃ c : ℕ, ∀ {p q t : ℕ}, 16 ≤ p → t ≤ 2^p → q ≤ 2^p →
      Linear p c (fun x : Field p => decide (legalRight q t x.2.2.1)) := by
  obtain ⟨a,ha⟩ := Local.of_fun permittedRight
  obtain ⟨r,hr⟩ := compare_exists
  refine ⟨?c,fun {p q t} hp ht hq => ?_⟩
  swap
  have he := (Eval.last p).same (Eval.small ht) hr hp (by decide) (by decide)
  have hl := (Eval.last p).less (Eval.small ht) hr hp (by decide) (by decide)
  have hw := (Eval.last p).less (Eval.small hq) hr hp (by decide) (by decide)
  have hb := (Wires.high p).fork ((Wires.negative p).fork (he.fork (hl.fork hw)))
  refine (hb.seq (Cost.single (Scale.word p) ha)).change ?_
  intro x
  cases h : hi x.2.2.1 <;> cases b : neg x.2.2.1 <;> simp [permittedRight,legalRight,h,b]

private def checkFields (z : Bool × Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && !(z.2.2.1 && z.2.2.2.1 && z.2.2.2.2.1 && z.2.2.2.2.2),
    z.1 && z.2.1,z.1)

theorem flag_cost :
    ∃ c : ℕ, ∀ {p q t g D : ℕ}, 16 ≤ p → t ≤ q → q*(g+1) = 2^p →
      (∃ j, q = 2^j) → Linear p c (flag (p:=p) q t g D) := by
  obtain ⟨a,ha⟩ := Local.of_fun checkFields
  obtain ⟨r,hr⟩ := compare_exists
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨s,hs⟩ := Wires.shifted
  obtain ⟨c,hc⟩ := right_cost
  refine ⟨?w,fun {p q t g D} hp ht hq hk => ?_⟩
  swap
  have hw := Atoms.width_bound hq
  have hv := ht.trans hw
  have hidx := (Eval.index p).less (Eval.small (Atoms.word_bound hq).le) hr hp (by decide) (by decide)
  have hbase := Eval.base hw hk
  have he := (hbase.quotient D hp (by decide)).same (Eval.header p) hr hp (by decide) (by decide)
  have hl := Eval.branch hm (hs p) (Eval.small hv) hbase
  have hleft := (Eval.first p).less hl hr hp (by decide) (by decide)
  have hright := hc hp hv hw
  have htest := hidx.fork (he.fork (hleft.fork hright))
  have hb := (Wires.live p).fork ((Wires.negative p).fork htest)
  refine (hb.seq (Cost.single (Scale.word p) ha)).change ?_
  intro x
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp [checkFields,flag,proper,legal,legalRight,or_assoc]

end HexagonV2.Ports
