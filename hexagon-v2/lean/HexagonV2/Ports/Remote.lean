import HexagonV2.Ports.Count

/-!
# Charging the three tables

We charge a local address to its occupied slot and a remote
address to the exponent of the bit product. If the remote table
overflows, the same count bounds the omitted coefficient.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}


open HexagonV2.Lookup

theorem side_sum (f : Side → ℕ) :
    ∑ S, f S = f .low + f .digit + f .high := by
  rw [show (univ : Finset Side) = {.low,.digit,.high} by decide]
  simp [add_assoc]

def within (q D k u : ℕ) (z : Records n (2^h) p) : Prop :=
  ∀ S, globals (questions S q D u z) ≤ 2^k

def charged (L : BatchReader n h k (D+2) u e) (q : ℕ)
    (z : Records n (2^h) p) : Side → L.Coins :=
  fun S => L.mask (questions S q D u z)

def targets (L : BatchReader n h k (D+2) u e) (q : ℕ)
    (z : Records n (2^h) p) : Side → L.Coins :=
  fun S => L.expected (questions S q D u z)

variable (Z : Setup p q t g s c r e B) {z : Records n (2^h) p}

theorem over_limit (hr : regular q t g Z.D z)
    (hw : ¬within q Z.D Z.k Z.u z) :
    32*2^p ≤ weight q z := by
  unfold within at hw
  push_neg at hw
  obtain ⟨S,hs⟩ := hw
  have hh := Z.remote.trans ((Nat.mul_le_mul_right _ hs.le).trans
    (far_count S Z.large Z.span Z.localSize hr))
  omega

theorem table_price (L : BatchReader n h Z.k (Z.D+2) Z.u e)
    (hr : regular q t g Z.D z) (hw : within q Z.D Z.k Z.u z) :
    8 * price (charged L q z) ≤ 8*p*occupancy z + weight q z := by
  have hs (S : Side) :
      24 * price (charged L q z S) ≤ 8*p*occupancy z + weight q z := by
    let a := questions S q Z.D Z.u z
    have hl : 24 * (e * (locals a * (Z.D+2+1)^3)) ≤ 8*p*occupancy z := by
      calc
        _ = 8 * (3 * e * (Z.D+2+1)^3) * locals a := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ Z.costHere) (local_count _ _)
    have hg : 24 * (e * (globals a * (Z.u+1)^3)) ≤ weight q z := by
      have ha : 48 * (e * (globals a * (Z.u+1)^3)) ≤ 2 * weight q z := by
        calc
          _ = globals a * (48 * e * (Z.u+1)^3) := by ring
          _ ≤ globals a * 2^Z.D := Nat.mul_le_mul_left _ Z.costThere
          _ ≤ _ := far_count S Z.large Z.span Z.localSize hr
      omega
    have hc := L.price_le a (hw S)
    rw [mul_add] at hc
    exact (Nat.mul_le_mul_left 24 hc).trans (by rw [mul_add]; exact Nat.add_le_add hl hg)
  rw [price_array,side_sum]
  have h₁ := hs .low
  have h₂ := hs .digit
  have h₃ := hs .high
  omega

end HexagonV2.Ports
