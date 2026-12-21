import UnitaryQFT.Product.TinyTaylor
import UnitaryQFT.Synthesis.Quarter
import UnitaryQFT.Synthesis.Flags

/-! A selected monomial either vanishes or contributes a fourth root
of unity. Its value is therefore encoded by just three Boolean flags. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Taylor Encoding UnitaryQFT.Correction

variable {s p q t g : ℕ}

def value (j : Terms s p q) (w : Shift s) :=
  unitPart (UnitaryQFT.Correction.weight (tests s p q) (degree s q) j) *
    accept (tests s p q) (0,0) w.2 w.1 j

def query (r : Word t → Option (Terms s p q)) (z : Shift s × Word t) :=
  (r z.2).elim (0:ℂ) (fun j => value j z.1)

theorem query_flags (r : Word t → Option (Terms s p q)) (z : Shift s × Word t) :
    ∃ b, flagValue b = query r z := by
  unfold query
  cases r z.2 with
  | none => exact ⟨(true,false,false),rfl⟩
  | some j =>
    have h (i : Label s p q) : ∃ t : ℝ, (tests s p q).coeff i = t * Complex.I :=
      ⟨2*Real.pi*coeff i, by simp only [tests];push_cast;ring⟩
    obtain ⟨a,b,he⟩ := weight_phase_of_imaginary (tests s p q) h j
    simp only [Option.elim,value,accept]
    split_ifs
    · exact ⟨(false,a,b),by simp [flagValue,he]⟩
    all_goals exact ⟨(true,false,false),by simp [flagValue]⟩

/-- The gate count of the flag lookup is the only cost left to pay
in addition to the linear cost of averaging and amplification. -/
def Selection (s p q g : ℕ) : Prop :=
  ∃ t ≤ g, ∃ r : Word t → Option (Terms s p q),
    (∀ w : Shift s,
      ‖(∑ i, query r (w,i)) / 2^t - series p q w‖ ≤ 1/(2:ℝ)^s) ∧
    FlagCircuit (query r) g

/-- A direct table gives a finite circuit for every selection rule.
We keep this cost separate from the linear target of Appendix K. -/
def tableCost (n : ℕ) := 2^n * (56*n+56) + 5

private theorem table {n : ℕ} (f : Word n → Bool) : Computes f (tableCost n) := by
  let test (x y : Word n) := !(x = y ∧ f y = true)
  have hc (y : Word n) : Computes (fun x => test x y) (56*n+5) := by
    by_cases h : f y = true
    · simpa [test,h] using (Modular.test_cost y).negate
    · simpa [test,h] using
        (Computes.proj (Projection.const (A:=Word n) true)).mono (Nat.zero_le (56*n+5))
  have hd := (Computes.every (f:=test) hc).negate
  convert hd using 1
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp [test]
  · simp [tableCost,Word,add_assoc]

abbrev Flags := Bool × Bool × Bool

theorem table_flags {D : Type} [Reg D] [Fintype D] [DecidableEq D]
    (f : D → Flags) : Computes f (3 * tableCost (width D)) := by
  obtain ⟨e,he,_⟩ := word_wiring D
  have hc (v : D → Bool) : Computes v (tableCost (width D)) := by
    have hh := (table (fun i => v (e i))).pre (show Projection e.symm from
      fun i => .inr (he.symm i))
    simpa using hh
  have h := (hc (fun x => (f x).1)).pair
    ((hc (fun x => (f x).2.1)).pair (hc (fun x => (f x).2.2)))
  exact h.mono (by omega)

theorem lookup (r : Word t → Option (Terms s p q)) :
    FlagCircuit (query r) (3 + 3*tableCost (s+s+t)) := by
  choose f hf using query_flags r
  let e : Equiv.Perm ((Shift s × Word t) × Flags) :=
    ⟨write f,write f,write_involutive f,write_involutive f⟩
  refine ⟨e,?_,fun x => ?_⟩
  · have hh := copy_compute (table_flags f)
    simp only [Shift,Flags,width_prod,width_word,width_bool] at hh
    exact hh
  · have he : e (x,(false,false,false)) = (x,f x) := by
      simpa only [Flags,zeros_prod,zeros_bool] using write_zero f x
    rw [he]; exact hf x

theorem finite_selection (hp : p = 8*q) (hq : 4 ≤ q) (hl : s ≤ 2^q) (hs : p ≤ s) :
    Selection s p q (32*s + (3 + 3*tableCost (s+s+32*s))) := by
  obtain ⟨r,hr⟩ := draw_exists hq (label_card hp hq hl hs) (budget (coeff_sum hp hq hl hs))
  obtain ⟨e,he,hf⟩ := lookup r
  refine ⟨32*s,by omega,r,fun w => ?_,e,he.mono (by omega) (by omega),hf⟩
  exact (hr w).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
