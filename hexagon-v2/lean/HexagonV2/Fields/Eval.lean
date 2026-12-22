import HexagonV2.Fields.Arithmetic

/-!
# Arithmetic expressions on a slot

We check the range of each natural expression separately from the
cost of evaluating its residue. The range is needed whenever we read
the result as a natural number, for example before a comparison.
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

/-- The factor k counts units of size 2^(2p). A product of two
p-bit inputs uses one unit. This lets us verify the arithmetic even
when a proposed word or bit position is out of range. -/
structure Eval (p k c : ℕ) (f : Field p → ℕ) : Prop where
  bound : ∀ x, f x ≤ k*2^(2*p)
  circuit : Linear p c (fun x => (f x : Wide p))

namespace Eval

variable {f g' : Field p → ℕ} {b' : Field p → Bool}

theorem exact_val (h : Eval p k c f) (hp : 16 ≤ p) (hk : k ≤ 32) (x : Field p) :
    (f x : Wide p).val = f x := by
  apply ZMod.val_natCast_of_lt
  calc
    _ ≤ _ := h.bound x
    _ ≤ 2^5 * 2^(2*p) := Nat.mul_le_mul_right _ hk
    _ = _ := (pow_add 2 5 (2*p)).symm
    _ < 2^(8*p) := Nat.pow_lt_pow_right (by decide) (by omega)

theorem number (hp : m ≤ 2^(2*p)) : Eval p 1 80 (fun _ => m) := by
  refine ⟨fun _ => by simpa,?_⟩
  apply Cost.of_comp (Computes.const _ (m : Wide p))
  · rw [width_word]; omega
  · omega

theorem wordValue {j : ℕ} (hj : j ≤ 2*p) {w : Field p → Word j} (h : Linear p c w) :
    Eval p 1 (c+80) (fun x => (w x).val) := by
  refine ⟨fun x => ?_,h.seq (Cost.of_comp (Arithmetic.pick_widen (8*p) j).compute ?_ ?_)⟩
  · rw [one_mul]
    exact (ZMod.val_lt _).le.trans (Nat.pow_le_pow_right (by decide) hj)
  · rw [width_word]; omega
  · omega

theorem location (hq : q ≤ 2^p) (hk : ∃ j, q = 2^j)
    {w : Field p → Word p} (h : Linear p c w) :
    Eval p 1 (c+80) (fun x => q*(w x).val) := by
  obtain ⟨j,rfl⟩ := hk
  refine ⟨fun x => ?_,h.seq (Cost.of_comp (up_pick j p (8*p)).compute ?_ ?_)⟩
  · rw [one_mul,two_mul,pow_add]
    exact Nat.mul_le_mul hq (ZMod.val_lt _).le
  · rw [width_word]; omega
  · omega

theorem add (h : Eval p k a f) (r : Eval p m b g') :
    Eval p (k+m) (a+b+3300) (fun x => f x + g' x) := by
  refine ⟨fun x => by rw [add_mul]; exact Nat.add_le_add (h.bound x) (r.bound x),?_⟩
  have he : Linear p 3300 (Arithmetic.value (s:=8*p)) :=
    Cost.of_comp (Arithmetic.read_cost _) (by omega) (by omega)
  exact ((h.circuit.fork r.circuit).seq he).change (fun x => (Nat.cast_add _ _).symm)

theorem compare (h : Eval p k a f) (r : Eval p m b g') (ht : compareCost t)
    (hp : 16 ≤ p) (hk : k ≤ 32) (hm : m ≤ 32) :
    Linear p (a+b+t) (fun x => (decide (f x < g' x),decide (f x = g' x))) := by
  apply ((h.circuit.fork r.circuit).seq (ht p)).change
  intro x
  simp only [Arithmetic.verdict,h.exact_val hp hk,r.exact_val hp hm]

theorem sub (h : Eval p k a f) (r : Eval p m b g') (ht : ClipCost t)
    (hp : 16 ≤ p) (hk : k ≤ 32) (hm : m ≤ 32) :
    Eval p k (a+b+t) (fun x => f x - g' x) := by
  refine ⟨fun x => (Nat.sub_le _ _).trans (h.bound x),?_⟩
  apply ((h.circuit.fork r.circuit).seq (ht p)).change
  intro x
  simp only [clipped,h.exact_val hp hk,r.exact_val hp hm]

theorem branch (ht : Mux t) (v : Linear p r b') (h : Eval p k a f) (g : Eval p m b g') :
    Eval p (k+m) (r+(a+b)+t*8) (fun x => if b' x then f x else g' x) := by
  have he : Linear p (t*8) (mux (A:=Wide p)) := by
    apply Cost.of_comp (ht _)
    · rw [mul_assoc,width_word]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [mul_assoc,width_word]
      have := (Arithmetic.round_length (8*p)).2
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨fun x => ?_,?_⟩
  · rw [add_mul]
    split
    · exact (h.bound x).trans (Nat.le_add_right _ _)
    · exact (g.bound x).trans (Nat.le_add_left _ _)
  · apply ((v.fork (h.circuit.fork g.circuit)).seq he).change
    intro x
    cases b' x <;> simp [mux]

theorem quotient (h : Eval p k c f) (D : ℕ) (hp : 16 ≤ p) (hk : k ≤ 32) :
    Eval p k (c+80) (fun x => f x / 2^D) := by
  have he : Linear p 80 (down (s:=8*p) D) :=
    Cost.of_comp (down_pick _ _).compute (by rw [width_word]; omega) (by omega)
  refine ⟨fun x => (Nat.div_le_self _ _).trans (h.bound x),?_⟩
  exact (h.circuit.seq he).change (fun x => by simp only [down,h.exact_val hp hk])

theorem narrow (h : Eval p k c f) (hw : w ≤ 8*p) (hp : 16 ≤ p) (hk : k ≤ 32) :
    Linear p (c+80) (fun x => (f x : Word w)) := by
  have he : Linear p 80 (Arithmetic.widen (s:=8*p) w) :=
    Cost.of_comp (Arithmetic.pick_widen _ _).compute (by rw [width_word]; omega) (by omega)
  exact (h.circuit.seq he).change (fun x => by simp only [Arithmetic.widen,h.exact_val hp hk])

theorem residue (h : Eval p k c f) (hD : D ≤ 2*p) (hp : 16 ≤ p) (hk : k ≤ 32) :
    Eval p 1 ((c+80)+80) (fun x => f x % 2^D) := by
  have he := wordValue hD (h.narrow (w:=D) (by omega) hp hk)
  simpa only [ZMod.val_natCast] using he

end Eval

end HexagonV2.Ports
