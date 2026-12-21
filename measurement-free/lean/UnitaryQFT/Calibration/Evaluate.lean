import UnitaryQFT.Calibration.Ratio

/-! A charged evaluation of the small polynomial. A single Horner
pass on a Q-entry table uses O(Q) products and additions on numbers
of O(Q) times the original precision. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Small
open Exact.Run

def pass (b : ℕ) (a : Poly s) (z : Gaussian) (k : ℕ) : ℕ → ℕ → Charged Gaussian
  | _,0 => ⟨Gaussian.ofInt 0,trial b⟩
  | i,j+1 =>
    let t := pass b a z k (i+1) j
    ⟨(t.out.mul z).add ((Gaussian.ofInt (a i)).scale (k*(j+1))),
      t.cost+12*trial b⟩

theorem pass_eq (b : ℕ) (a : Poly s) (z : Gaussian) (k i n : ℕ) :
    (pass b a z k i n).out = horner a z k i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [pass,horner,ih]

theorem pass_cost (b : ℕ) (a : Poly s) (z : Gaussian) (k i n : ℕ) :
    (pass b a z k i n).cost = (12*n+1)*trial b := by
  induction n generalizing i with
  | zero => simp [pass]
  | succ n ih => simp only [pass,ih]; ring

/-- Each shift fits in the same width, at every intermediate step. -/
theorem pass_width {a : Poly s} {z : Gaussian} {b : ℕ}
    (h : size a ≤ 2^d) (hz : ‖z.val k‖ ≤ 1) (i n : ℕ)
    (hn : n ≤ 2^s) (hb : k*2^s + (s+d) ≤ b) :
    (pass b a z k i n).out.Fits b := by
  have he := horner_fits h hz i n hn
  rw [pass_eq]
  have hw : k*n+(s+d) ≤ b := (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _).trans hb
  exact ⟨he.1.trans (pow_le_pow_right₀ (by decide) hw),he.2.trans (pow_le_pow_right₀ (by decide) hw)⟩

def unitWidth (s d t m : ℕ) := Root.bits s t + 2*s + d + m + 8
def longWidth (s d t m : ℕ) := unitWidth s d t m * 2^s

theorem long_le (s d t m : ℕ) :
    (Root.bits s t+1)*2^s + (s+(d+s+2)) + m ≤ longWidth s d t m := by
  rw [longWidth,show unitWidth s d t m = Root.bits s t+1+(s+(d+s+2)+m+5) by
    unfold unitWidth; omega,add_mul (Root.bits s t+1)]
  have hh := Nat.le_mul_of_pos_right (s+(d+s+2)+m+5) (show 0 < 2^s by positivity)
  omega

def select (a : Poly s) (d t m : ℕ) : Charged Cuts :=
  let b := longWidth s d t m
  let z := root s t
  let h := pass b a z.out (Root.bits s t+1) 0 (2^s)
  let c := cuts b h.out (shift s t d) m
  ⟨c.out,z.cost+h.cost+c.cost⟩

theorem select_eq (a : Poly s) (d t m : ℕ)
    (hz : (evaluate a t).val (shift s t d) ≠ 0)
    (h : (Cuts.compute (evaluate a t) (shift s t d) m).Valid m) :
    (select a d t m).out = Cuts.compute (evaluate a t) (shift s t d) m := by
  simp only [select,pass_eq,root_eq]
  exact cuts_eq (by have := long_le s d t m; omega) hz h

private theorem scale_three (s L : ℕ) (hL : 1 ≤ L) :
    (12*2^s+1)*(512*(L*2^s)^2) + 10240*(registers (L*2^s))^3 ≤
      20000000 * (2^s)^3 * L^3 := by
  have hs : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  have he : 1 ≤ L*2^s := by nlinarith
  have hw : registers (L*2^s) ≤ 12*(L*2^s) := by unfold registers; omega
  calc
    _ ≤ (13*(L*2^s))*(512*(L*2^s)^2) + 10240*(12*(L*2^s))^3 := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
    _ ≤ _ := by ring_nf; omega

theorem select_cost (a : Poly s) (d t m : ℕ) :
    (select a d t m).cost ≤ 21000000 * (2^s)^3 * (unitWidth s d t m)^4 := by
  let L := unitWidth s d t m
  let b := longWidth s d t m
  have hl : 1 ≤ L := by unfold L unitWidth; omega
  have hb : 1 ≤ b := hl.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hr : (root s t).cost ≤ 512*L^4 := by
    refine (root_bound s t).trans ?_
    have ht : Root.bits s t + 4 ≤ L := by unfold L unitWidth; omega
    have hh : s+1 ≤ L := by unfold L unitWidth; omega
    calc
      _ ≤ L*L*(512*L^2) := by gcongr
      _ = _ := by ring
  simp only [select,pass_cost]
  rw [add_assoc]
  refine (Nat.add_le_add hr (Nat.add_le_add (Nat.mul_le_mul_left _ (trial_bound b hb))
    (cuts_cost b _ _ _ (by have := long_le s d t m; unfold b; omega)))).trans ?_
  refine (Nat.add_le_add_left (scale_three s L hl) _).trans ?_
  have h₁ := Nat.le_mul_of_pos_left (512*L^4) (show 0 < (2^s)^3 by positivity)
  have h₂ := Nat.mul_le_mul_left (20000000*(2^s)^3) (Nat.pow_le_pow_right hl (by decide : 3 ≤ 4))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  change _ ≤ 21000000 * (2^s)^3 * L^4
  ring_nf
  omega

end Small
end UnitaryQFT.Preprocessing.Calibration
