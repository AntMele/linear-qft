import LinearQFT.Decoder.Binary
import LinearQFT.Resource.Batch

/-!
The bit seen in a sum modulo 2^p includes the carry from lower positions.
All divisions in this file are Euclidean divisions of natural numbers.
-/

namespace LinearQFT.Decoder
open Finset
open scoped symmDiff

variable {m h p : ℕ}

def plane (z : Fin m → Word p) (k : ℕ) : Mask m :=
  univ.filter (fun i => bit (z i) k = true)

def prev (z : Fin m → Word p) (k : ℕ) : Mask m :=
  univ.filter (fun i => previous (z i) k = true)

@[simp] theorem mem_plane (z : Fin m → Word p) (k : ℕ) (i : Fin m) :
    i ∈ plane z k ↔ bit (z i) k = true := by simp [plane]

@[simp] theorem prev_start (z : Fin m → Word p) : prev z 0 = ∅ := by
  ext i; simp [prev, previous]

theorem prev_succ (z : Fin m → Word p) (k : ℕ) : prev z (k+1) = plane z k := rfl

theorem layer_eq (z : Fin m → Word p) (k : ℕ) :
    Resource.layer z k = plane z k ∆ prev z k := by
  ext i
  simp only [Resource.layer, mem_filter, mem_univ, true_and, transition, mem_symmDiff,
    mem_plane, prev]
  cases bit (z i) k <;> cases previous (z i) k <;> simp

def oddMask (c : Fin h → ℕ) : Mask h := univ.filter fun j => c j % 2 = 1

@[simp] theorem mem_oddMask (c : Fin h → ℕ) (j : Fin h) :
    j ∈ oddMask c ↔ c j % 2 = 1 := by simp [oddMask]

namespace Graph

def sums (G : Graph m h) (z : Fin m → Word p) (j : Fin h) : Word p :=
  ∑ i ∈ G.row j, z i

def lowSum (G : Graph m h) (z : Fin m → Word p) (k : ℕ) (j : Fin h) : ℕ :=
  ∑ i ∈ G.row j, (z i).val % 2^k

def carry (G : Graph m h) (z : Fin m → Word p) (k : ℕ) (j : Fin h) : ℕ :=
  G.lowSum z k j / 2^k

def nextCarry (G : Graph m h) (c : Fin h → ℕ) (b : Mask m) (j : Fin h) : ℕ :=
  (c j + (b ∩ G.row j).card) / 2

def streamInput (G : Graph m h) (s : Fin h → Word p) (k : ℕ)
    (c : Fin h → ℕ) (last : Mask m) : Mask h :=
  plane s k ∆ oddMask c ∆ G.syndrome last

@[simp] theorem carry_start (G : Graph m h) (z : Fin m → Word p) :
    G.carry z 0 = fun _ => 0 := by
  funext j
  simp [carry, lowSum, Nat.mod_one]

theorem lowSum_next (G : Graph m h) (z : Fin m → Word p) (k : ℕ) (j : Fin h) :
    G.lowSum z (k+1) j = G.lowSum z k j + 2^k * (plane z k ∩ G.row j).card := by
  rw [lowSum, lowSum, inter_comm, card_inter_as_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mod_digit, digit_if]
  simp only [mem_plane, bit]

theorem carry_next (G : Graph m h) (z : Fin m → Word p) (k : ℕ) :
    G.carry z (k+1) = G.nextCarry (G.carry z k) (plane z k) := by
  funext j
  rw [carry, lowSum_next, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity)]
  rfl

theorem sums_val (G : Graph m h) (z : Fin m → Word p) (j : Fin h) :
    (G.sums z j).val = (∑ i ∈ G.row j, (z i).val) % 2^p := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp [sums]

theorem sums_bit (G : Graph m h) (z : Fin m → Word p) {k : ℕ} (hk : k < p)
    (j : Fin h) : bit (G.sums z j) k = true ↔
      (G.carry z k j + (plane z k ∩ G.row j).card) % 2 = 1 := by
  rw [bit, sums_val, Nat.testBit_mod_two_pow]
  simp only [decide_eq_true hk, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, sum_nat_mod]
  change G.lowSum z (k+1) j % 2^(k+1) / 2^k = 1 ↔ _
  rw [pow_succ, Nat.mod_mul_right_div_self, lowSum_next,
    Nat.add_mul_div_left _ _ (by positivity)]
  rfl

theorem measured_plane (G : Graph m h) (z : Fin m → Word p) {k : ℕ} (hk : k < p) :
    plane (G.sums z) k = G.syndrome (plane z k) ∆ oddMask (G.carry z k) := by
  ext j
  rw [mem_plane, sums_bit G z hk, mem_symmDiff, mem_syndrome, mem_oddMask]
  omega

theorem stream_correct (G : Graph m h) (z : Fin m → Word p) {k : ℕ} (hk : k < p) :
    G.streamInput (G.sums z) k (G.carry z k) (prev z k) = G.syndrome (Resource.layer z k) := by
  rw [streamInput, measured_plane _ _ hk, symmDiff_symmDiff_cancel_right,
    layer_eq, syndrome_xor]

theorem nextCarry_bound {G : Graph m h} {D : ℕ} (hb : G.Bounded D) {c : Fin h → ℕ}
    (hc : ∀ j, c j ≤ D) (b : Mask m) (j : Fin h) : G.nextCarry c b j ≤ D := by
  have he := (card_le_card (inter_subset_right (s₁ := b) (s₂ := G.row j))).trans (hb j)
  unfold nextCarry
  have := hc j
  omega

end Graph
end LinearQFT.Decoder
