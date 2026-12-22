import UnitaryQFT.Drawing.Range

/-! The running upper endpoint tests a new point against every preceding point. One extra bit records whether the sequence uses the long coefficient. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def single (z : Word k) (v : Bool) : Report k :=
  ((z.val:Word (k+1)),((z.val+1:ℕ):Word (k+1)),false,v)

@[simp] theorem single_low (z : Word k) (v : Bool) : (single z v).1.val = z.val := by
  have hh : z.val < 2^(k+1) := by have := ZMod.val_lt z;rw [pow_succ];omega
  simp only [single,ZMod.val_natCast,Nat.mod_eq_of_lt hh]

@[simp] theorem single_high (z : Word k) (v : Bool) : (single z v).2.1.val = z.val + 1 := by
  have hh : z.val + 1 < 2^(k+1) := by
    have := ZMod.val_lt z
    have : 0 < 2^k := by positivity
    rw [pow_succ];omega
  simp only [single,ZMod.val_natCast,Nat.mod_eq_of_lt hh]

def summary (z : ℕ → Word k) (v : ℕ → Bool) :=
  (reduce k).scan (fun i => single (z i) (v i))

variable (z : ℕ → Word k) (v : ℕ → Bool)

theorem succ (n : ℕ) : summary z v (n+1) = link (summary z v n) (single (z n) (v n)) := rfl

theorem upper (a n : ℕ) :
    (summary z v n).2.1.val ≤ a ↔ ∀ i < n, (z i).val < a := by
  induction n with
  | zero => simp [summary,Reducer.scan,reduce,empty]
  | succ n ih =>
    rw [succ,high,max_le_iff,ih,single_high]
    exact ⟨fun ⟨ha,hb⟩ i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact ha i h
      · exact hb,
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

theorem sorted (n : ℕ) :
    (summary z v n).2.2.1 = false ↔ ∀ j < n, ∀ i < j, (z i).val < (z j).val := by
  induction n with
  | zero => simp [summary,Reducer.scan,reduce,empty]
  | succ n ih =>
    rw [succ,←Bool.not_eq_true,fails,single_low,
      show (single (z n) (v n)).2.2.1 = false by rfl]
    simp only [Bool.false_eq_true,false_or,not_or,not_lt,Bool.not_eq_true,upper,ih]
    refine ⟨fun ⟨ha,hb⟩ j hj => ?_,fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · exact ha j h
    · exact hb

theorem any_long (n : ℕ) :
    (summary z v n).2.2.2 = true ↔ ∃ i < n, v i = true := by
  induction n with
  | zero => simp [summary,Reducer.scan,reduce,empty]
  | succ n ih =>
    rw [succ,present,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
      · exact Or.inl ⟨i,h',h⟩
      · exact Or.inr h

end Drawing

end UnitaryQFT.Preprocessing.Wired
