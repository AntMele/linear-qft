import UnitaryQFT.Payloads.Certified
import UnitaryQFT.Bootstrap.Tables
import UnitaryQFT.Calibration.Products
import UnitaryQFT.Inverse.Cutoff

/-! Fix the encoder and the group size once. The proof of distance is never evaluated by the circuit generator. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}

open Calibration Payloads


structure Setup where
  reader : Reader
  rate : ℝ
  distance : ℝ
  rate_pos : 0 < rate
  distance_pos : 0 < distance
  choice : Choice reader rate distance
  matrices : ∀ {I : Type} [Fintype I] [DecidableEq I] (i : Index I),
    0 < i.count → Nonempty (Matrices reader i rate distance)

theorem setup_exists : Nonempty Setup := by
  obtain ⟨r,α,η,hα,hη,h⟩ := Arguments.fixed
  obtain ⟨c⟩ := Pivots.choose r hα hη
  exact ⟨⟨r,α,η,hα,hη,c,h⟩⟩

namespace Setup

def group (z : Setup) := z.choice.group

theorem positive (z : Setup) : 1 ≤ z.group := z.choice.positive

structure Room (z : Setup) (n s : ℕ) : Prop where
  word : 1 ≤ s
  large : z.group*(3*(Nat.clog 2 s+1)) ≤ n

variable {z : Setup}

theorem Room.nonempty (h : z.Room n s) : 0 < n :=
  lt_of_lt_of_le (Nat.mul_pos z.positive (by omega)) h.large

omit [Fintype I] [DecidableEq I] in
theorem Room.ready (h : z.Room i.count s) : Ready z.choice i s :=
  ⟨z.rate_pos,z.distance_pos,h.nonempty,h.word,h.large⟩

def generate (z : Setup) (i : Index I) (h : z.Room i.count s)
    (u : Circuit (Shift s)) : Circuit (Input I s) :=
  runBatch (z.matrices i h.nonempty) h.ready u

end Setup

def small (g : ℕ) := 2+2*g

def innerWidth (C b : ℕ) := divisor (Preprocessing.Seed.exponent C)*b-1

theorem inner_eq (C : ℕ) {b : ℕ} (h : 1 ≤ b) :
    innerWidth C b + 1 = divisor (Preprocessing.Seed.exponent C)*b := by
  exact Nat.sub_add_cancel (Nat.mul_pos (divisor_pos _) h)

theorem inner_side {b : ℕ} (C : ℕ) (hb : ∃ t, b = 2^t) :
    side C (innerWidth C b) = b := by
  obtain ⟨t,rfl⟩ := hb
  unfold side subword
  rw [inner_eq C (b:=2^t) (Nat.one_le_pow _ _ (by decide)),Nat.mul_div_cancel_left _ (divisor_pos _),
    Nat.log_pow (by decide : 1 < 2)]

def Good (C j : ℕ) := ∀ {b : ℕ}, (∃ t, b=2^t) → 16 ≤ b →
  ∀ (X : Bootstrap.ProductList), X.Fits b C →
    ∃ L : Calibration.Local b, Has (localList b j X.gates) (Calibration.matrix L.amplitude) ∧
      ∃ a v, L.Valid (2*Dyadic.wordWidth (innerWidth C b)) a v

theorem good_exists (C : ℕ) : ∃ j, Good C j := by
  obtain ⟨j,_,hj⟩ := from_seed C
  refine ⟨j,?_⟩
  intro b hd hb X hx
  let p := innerWidth C b
  have hh : 16*divisor (Preprocessing.Seed.exponent C) ≤ p+1 := by
    rw [inner_eq _ (by omega),mul_comm 16]
    exact Nat.mul_le_mul_left _ hb
  have he : b = side C p := (inner_side C hd).symm
  have H (s : ℕ) (e : s = side C p) (h : X.Fits s C) :
      ∃ L : Calibration.Local s, Has (localList s j X.gates) (Calibration.matrix L.amplitude) ∧
        ∃ a v, L.Valid (2*Dyadic.wordWidth p) a v := by
    subst s
    exact ⟨_,local_has C p j X.gates,_,_,(hj X.gates hh h.1 h.2.1 h.2.2.1 h.2.2.2).2⟩
  exact H b he hx

end Inner

end UnitaryQFT.Preprocessing.Wired
