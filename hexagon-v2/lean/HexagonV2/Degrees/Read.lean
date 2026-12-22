import HexagonV2.Expansion.Weight
import HexagonV2.Lookup.DrawCost
import HexagonV2.Transport.Degrees

/-!
# Sampling the two lengths in every nonempty group

A live leaf specifies a positive degree and the length of the list of
extra comparisons. The same leaf chooses both lengths.
-/

noncomputable section
namespace HexagonV2.Degrees
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Transport
open HexagonV2.Arithmetic HexagonV2.Expansion HexagonV2.Marks HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Multiplicity
open UnitaryQFT.Preprocessing.Wired.Select
open scoped Classical
variable {p g n s k w c a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Pairing (p : ℕ) := Word p × Word p
abbrev Inputs (g p : ℕ) := Transport.Degrees g p
abbrev ListData (g p : ℕ) := Table (Pairing p) g

def chart (x : Inputs g p) : ListData g p :=
  fun i => (decide (x.1 i ≠ 0),x.1 i,x.2 i)

def back (y : ListData g p) : Inputs g p := (fun i => (y i).2.1,fun i => (y i).2.2)

def correctFlags (y : ListData g p) : Prop :=
  ∀ i, (y i).1 = decide ((y i).2.1 ≠ 0)

def test (y : ListData g p) : Prop :=
  correctFlags y ∧ 0 < degree (back y).1 ∧ degree (back y).1 ≤ slots p ∧
    degree (back y).2 < extra p

theorem chart_ok (x : Inputs g p) (h : active x.1 x.2) : Canonical (chart x) := by
  intro i hi
  simp [chart] at hi
  have he := h.2.2.2 i (by simp [hi])
  simp [chart,hi,show x.2 i = 0 by simpa using he,Pairing]

theorem test_chart (x : Inputs g p) (h : active x.1 x.2) : test (chart x) :=
  ⟨fun _ => rfl,h.1,h.2.1,h.2.2.1⟩

theorem from_test (y : ListData g p) (hc : Canonical y) (ht : test y) :
    chart (back y) = y ∧ active (back y).1 (back y).2 := by
  refine ⟨funext (fun i => Prod.ext (ht.1 i).symm rfl),ht.2.1,ht.2.2.1,ht.2.2.2,?_⟩
  intro i hi
  have hz : (y i).2.1 = 0 := by simpa [back] using hi
  have he := hc i (by rw [ht.1,hz]; simp)
  simp [back,he,Pairing]

theorem chart_busy (x : Inputs g p) (h : active x.1 x.2) : busy (chart x) = true := by
  rw [busy_eq]
  by_contra! hh
  have he : x.1 = 0 := by
    funext i
    simpa [chart] using hh i
  exact Nat.ne_of_gt h.1 ((Grouped.degree_zero _).mpr he)

theorem chart_pop (x : Inputs g p) : population (chart x) ≤ degree x.1 := by
  refine sum_le_sum fun i _ => ?_
  simp only [chart,values,decide_eq_true_eq]
  split
  · exact Nat.pos_of_ne_zero (by simp_all)
  · omega

abbrev Bits (T : Tree w c) (p : ℕ) := Rolls T (Pairing p)

def read (T : Tree w c) (z : Bits T p) : Inputs (2^w) p × Bool × Bits T p :=
  let v := draw T (true,z)
  (back v.1,v.2.1 && decide (test v.1),v.2.2)

variable (T : Tree w c) (x : Inputs (2^w) p) (z : Bits T p)

theorem right (h : active x.1 x.2) (hz : Fits (drawMask T (chart x)) (drawExpected T (chart x)) z) :
    read T z = (x,true,drawMask T (chart x)) := by
  have he := draw_complete T _ z (chart_ok x h) hz
  rw [chart_busy x h] at he
  simp [read,he,test_chart x h]
  rfl

theorem accepted :
    ((read T z).2.1 = true ∧ (read T z).1 = x) ↔
      active x.1 x.2 ∧ Fits (drawMask T (chart x)) (drawExpected T (chart x)) z := by
  constructor
  · simp only [read,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨hv,ht⟩,rfl⟩
    obtain ⟨he,h⟩ := from_test _ (draw_clean T _) ht
    refine ⟨h,draw_valid T _ z ?_ ?_⟩
    · rw [chart_busy _ h]; exact he.symm
    · rwa [chart_busy _ h]
  · rintro ⟨h,hz⟩; rw [right T x z h hz]; exact ⟨rfl,rfl⟩

theorem bound (hw : w ≤ p) : price (drawMask T (chart x)) ≤ 4*p*degree x.1 := by
  apply (draw_price _ _).trans
  exact Nat.mul_le_mul (by simp [Pairing]; omega) (chart_pop _)

end HexagonV2.Degrees
