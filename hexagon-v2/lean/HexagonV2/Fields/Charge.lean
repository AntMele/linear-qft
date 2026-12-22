import HexagonV2.Fields.Base

/-!
# Computing the slot contribution to the exponent

Natural subtraction is evaluated in the order specified by the
formula. Nonzero charges depend on the active product and filler
flags. Only a live product fixes its label register.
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

theorem exponent_eval :
    ∃ c : ℕ, ∀ {p q : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      Eval p 7 c (fun x => exponent q x.2.2) := by
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨r,hr⟩ := clip_exists
  obtain ⟨s,hs⟩ := Wires.shifted
  refine ⟨?c,fun {p q} hp hq hk => ?_⟩
  swap
  have hc := Eval.branch hm (Wires.high p) (Eval.zero p) (Eval.small hq)
  have hd := Eval.branch hm (hs p) (Eval.zero p) (Eval.base hq hk)
  have he := (hc.add hd).add (Eval.small hq)
  have h1 := he.sub (Eval.first p) hr hp (by decide) (by decide)
  have h2 := h1.sub (Eval.last p) hr hp (by decide) (by decide)
  have h3 := h2.sub (Eval.three hp) hr hp (by decide) (by decide)
  exact h3.add ((Eval.digit hp).add (Eval.one p))

theorem amount_eval :
    ∃ c : ℕ, ∀ {p q : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      Eval p 10 c (amount q) := by
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨r,hr⟩ := exponent_eval
  refine ⟨?c,fun {p q} hp hq hk => ?_⟩
  swap
  have hf := Eval.branch hm (Wires.live p) (hr hp hq hk) (Eval.zero p)
  have hg := Eval.branch hm (Wires.filling p) (Eval.filler hp) (Eval.zero p)
  exact hf.add hg

theorem charge_cost :
    ∃ c : ℕ, ∀ {p q : ℕ}, 16 ≤ p → q ≤ 2^p → (∃ j, q = 2^j) →
      Linear p c (charge (p:=p) q) := by
  obtain ⟨c,hc⟩ := amount_eval
  exact ⟨c,fun {_ _} hp hq hk => (hc hp hq hk).circuit⟩

theorem amount_bound (hp : 16 ≤ p) (hq : q ≤ 2^p) (hk : ∃ j, q = 2^j) (f : Field p) :
    (charge q f).val = amount q f := by
  obtain ⟨c,hc⟩ := amount_eval
  exact (hc hp hq hk).exact_val hp (by decide) f

theorem chargeMask_cost (p : ℕ) : Linear p 500 (chargeMask (p:=p)) := by
  have hh := (Wires.live p).comp.seq (pin_cost (Label p))
  apply Cost.of_comp hh
  · simp only [Label,Item,width_prod,width_word,width_bool]
    omega
  · have hu := (Arithmetic.round_length (width (Label p))).2
    simp only [Label,Item,width_prod,width_word,width_bool] at hu ⊢
    omega

end HexagonV2.Ports
