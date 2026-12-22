import UnitaryQFT.Crossing.Bins

/-! Taking the low i bits of a uniform q-bit word gives a uniform integer below 2^i. The same operation implements the comparison at each displacement. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


theorem low_avg (hi : i ≤ q) (f : ℕ → ℂ) :
    avg (fun u : Word q => f (u.val % 2^i)) =
      (∑ j ∈ range (2^i), f j)/2^i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [←avg_equiv (joinEquiv l i) (fun z => f z.2.val)
    (fun u => f (u.val%2^i)) (by rintro ⟨x,y⟩;simp only [join_apply,join_low]),avg_pairs]
  simp only [avg_constant, avg_words]
  rw [sum_word_range]
  exact congrArg (· / (2:ℂ)^i) (sum_congr rfl fun j hj => by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)])

theorem full_avg (f : ℕ → ℂ) :
    avg (fun u : Word q => f u.val) = (∑ j ∈ range (2^q), f j)/2^q := by
  simpa only [Nat.mod_eq_of_lt (ZMod.val_lt _)] using low_avg (le_refl q) f

theorem upto (hi : i ≤ q) (hd : d ≤ 2^i) (f : ℕ → ℂ) :
    avg (fun u : Word q => if u.val%2^i < d then f (u.val%2^i) else 0) =
      (∑ j ∈ range d, f j)/2^i := by
  have hh := low_avg hi (fun j => if j < d then f j else 0)
  rw [shorter f hd] at hh
  exact hh

theorem coin (hi : i ≤ q) (hd : d ≤ 2^i) :
    avg (fun u : Word q => if u.val%2^i < d then (1:ℂ) else 0) = d/2^i := by
  simpa using upto hi hd (fun _ => 1)

variable {A B : Type} [Fintype A] [Fintype B]

theorem avg_last (z : ℂ) (f : A → ℂ) :
    avg (fun i => f i*z) = avg f*z := by rw [avg,avg,←sum_mul,div_mul_eq_mul_div]

theorem avg_times (f : A → ℂ) (g : B → ℂ) [Nonempty B] :
    avg (fun z : A × B => f z.1 * g z.2) = avg f * avg g := by
  rw [avg_pairs]
  simp only [avg_mul,avg_last]

theorem avg_conj (f : A → ℂ) : avg (fun x => conj (f x)) = conj (avg f) := by
  simp [avg]

theorem avg_norm (f : A → ℂ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ a, ‖f a‖ ≤ r) :
    ‖avg f‖ ≤ r := by
  by_cases hn : Fintype.card A = 0
  · simpa [avg,hn] using hr
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

end Crossing

end UnitaryQFT.Preprocessing.Wired
