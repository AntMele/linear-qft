import HexagonV2.Fields.Base

/-!
# Computing both addresses of each query

A shift and a comparison determine whether the low-side address is
distant. The high-side address always uses the local interval, while
the scalar digit test switches tables at the local cutoff.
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

/-- The low side tests the shift register or a bit of the present,
preceding or more distant input interval. -/
theorem low_query_cost :
    ∃ c : ℕ, ∀ {p q D u : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      D+2 ≤ p → u ≤ 2*p → Linear p c (query (p:=p) .low q D u) := by
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨a,ha⟩ := Local.combine
  obtain ⟨t,ht⟩ := compare_exists
  obtain ⟨s,hs⟩ := Wires.shifted
  refine ⟨?c,fun {p q D u} hp hq hk hD hu => ?_⟩
  swap
  have hw : D ≤ 2*p := by omega
  have hgrp := (Eval.first p).quotient D hp (by decide)
  have he := (hgrp.add (Eval.one p)).less (Eval.header p) ht hp (by decide) (by decide)
  have hfar := ((hs p).seq (Cost.single (Scale.word p) Arithmetic.negate)).both he (Scale.word p) ha
  have hsft := ((Eval.base hq hk).add (Eval.first p)).residue hw hp (by decide)
  have hthird := (Eval.third hD).add hsft
  have hprev := hgrp.less (Eval.header p) ht hp (by decide) (by decide)
  have hseg := Eval.branch hm hprev (Eval.segment hD) (Eval.zero p)
  have hfirst := hseg.add ((Eval.first p).residue hw hp (by decide))
  have hhere := Eval.branch hm (hs p) hthird hfirst
  have hloc := hhere.narrow (w:=D+2) (by omega) hp (by decide)
  have hgl := (Eval.first p).narrow (w:=u) (by omega) hp (by decide)
  refine ((Wires.live p).fork (hfar.fork (hloc.fork hgl))).change ?_
  intro x
  simp only [query,request,here,there,far,decide_eq_true_eq]

theorem high_query_cost :
    ∃ c : ℕ, ∀ {p q D u : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      D+2 ≤ p → u ≤ 2*p → Linear p c (query (p:=p) .high q D u) := by
  obtain ⟨m,hm⟩ := mux_cost
  refine ⟨?c,fun {p q D u} hp hq hk hD hu => ?_⟩
  swap
  have hw : D ≤ 2*p := by omega
  have hslot := ((Eval.base hq hk).add (Eval.last p)).residue hw hp (by decide)
  have hseg := Eval.branch hm (Wires.high p) (Eval.segment hD) (Eval.zero p)
  have hhere := hseg.add hslot
  have hloc := hhere.narrow (w:=D+2) (by omega) hp (by decide)
  have hgl := (Eval.zero p).narrow (w:=u) (by omega) hp (by decide)
  have hfar := Cost.const (Scale.word p) (Field p) false
    (by rw [width_bool]; omega : width Bool ≤ 1*(p+1))
  exact (Wires.live p).fork (hfar.fork (hloc.fork hgl))

theorem digit_query_cost :
    ∃ c : ℕ, ∀ {p q D u : ℕ}, 16 ≤ p → D+2 ≤ p → u ≤ 2*p →
      Linear p c (query (p:=p) .digit q D u) := by
  obtain ⟨t,ht⟩ := compare_exists
  refine ⟨?c,fun {p q D u} hp hD hu => ?_⟩
  swap
  have he := (Eval.digit hp).less (Eval.segment hD) ht hp (by decide) (by decide)
  have hfar := he.seq (Cost.single (Scale.word p) Arithmetic.negate)
  have hslot := (Eval.digit hp).residue (D:=D) (by omega) hp (by decide)
  have hloc := hslot.narrow (w:=D+2) (by omega) hp (by decide)
  have hgl := (Eval.digit hp).narrow (w:=u) (by omega) hp (by decide)
  have hv := (Wires.live p).fork (hfar.fork (hloc.fork hgl))
  refine hv.change ?_
  intro x
  simp only [query,request,here,there,far]
  congr 2
  exact Bool.eq_iff_iff.mpr (by simp)

theorem query_cost :
    ∃ c : ℕ, ∀ {p q D u : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      D+2 ≤ p → u ≤ 2*p → ∀ S, Linear p c (query (p:=p) S q D u) := by
  obtain ⟨a,ha⟩ := low_query_cost
  obtain ⟨b,hb⟩ := high_query_cost
  obtain ⟨c,hc⟩ := digit_query_cost
  refine ⟨a+b+c,fun {p q D u} hp hq hk hD hu S => ?_⟩
  cases S with
  | low => exact (ha hp hq hk hD hu).mono (by omega)
  | high => exact (hb hp hq hk hD hu).mono (by omega)
  | digit => exact (hc (q:=q) hp hD hu).mono (by omega)

end HexagonV2.Ports
