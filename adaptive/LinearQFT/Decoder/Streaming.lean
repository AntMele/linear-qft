import LinearQFT.Decoder.Carry

/-!
The streaming decoder uses only the measured sums and the current cursor.
It never receives the true bits, carries, or transition locations.
-/

namespace LinearQFT.Decoder
open Finset
open scoped symmDiff

variable {m h p d D : ℕ}

structure Registers (m h : ℕ) where
  last : Mask m
  carry : Fin h → ℕ
  written : Fin m → ℕ

namespace Graph

variable {G : Graph m h}

def advance (G : Graph m h) (d D : ℕ) (s : Fin h → Word p)
    (k : ℕ) (r : Registers m h) : Registers m h :=
  let γ := G.binary d D (G.streamInput s k r.carry r.last)
  let b := γ ∆ r.last
  ⟨b, G.nextCarry r.carry b, fun i => r.written i + 2^k * if i ∈ b then 1 else 0⟩

def stream (G : Graph m h) (d D : ℕ) (s : Fin h → Word p) : ℕ → Registers m h
  | 0 => ⟨∅, fun _ => 0, fun _ => 0⟩
  | k+1 => G.advance d D s k (G.stream d D s k)

def decode (G : Graph m h) (d D : ℕ) (s : Fin h → Word p) (i : Fin m) : Word p :=
  ↑((G.stream d D s p).written i)

def InRange (d : ℕ) (r : ℝ) (z : Fin m → Word p) : Prop :=
  ∀ k : Fin p, (↑((d+1)*(Resource.layer z k).card) : ℝ) ≤ r

/-- After k passes, the output array holds exactly the k low bits. -/
theorem stream_invariant {r : ℝ} (hd : 0 < d) (hr : G.Regular d) (hb : G.Bounded D)
    (he : G.Expands d r) {z : Fin m → Word p} (hz : InRange d r z) (k : ℕ) (hk : k ≤ p) :
    G.stream d D (G.sums z) k =
      ⟨prev z k, G.carry z k, fun i => (z i).val % 2^k⟩ := by
  induction k with
  | zero => simp [stream, Nat.mod_one]
  | succ k ih =>
    have hkp : k < p := hk
    have hc := binary_correct hd hr hb he (hz ⟨k,hkp⟩)
    rw [stream, ih (by omega), advance]
    simp only [stream_correct G z hkp]
    change G.binary d D (G.syndrome (Resource.layer z k)) = _ at hc
    rw [hc, layer_eq, symmDiff_symmDiff_cancel_right, prev_succ, carry_next]
    congr 1
    funext i
    rw [mod_digit, digit_if]
    simp only [mem_plane, bit]

theorem decode_correct {r : ℝ} (hd : 0 < d) (hr : G.Regular d) (hb : G.Bounded D)
    (he : G.Expands d r) {z : Fin m → Word p} (hz : InRange d r z) :
    G.decode d D (G.sums z) = z := by
  funext i
  rw [decode, stream_invariant hd hr hb he hz p le_rfl]
  simp [Nat.mod_eq_of_lt (ZMod.val_lt (z i))]

/-- Every input, even a syndrome outside the correction radius, uses
bounded carries and writes at most one new bit per word per iteration. -/
theorem stream_bounds (d : ℕ) (hb : G.Bounded D) (s : Fin h → Word p) (k : ℕ) :
    (∀ j, (G.stream d D s k).carry j ≤ D) ∧ (∀ i, (G.stream d D s k).written i < 2^k) := by
  induction k with
  | zero => simp [stream]
  | succ k ih =>
    rw [stream, advance]
    refine ⟨nextCarry_bound hb ih.1 _, fun i => ?_⟩
    dsimp only
    rw [pow_succ]
    have := ih.2 i
    split <;> omega

/-- The measured phase and shift sums are decoded separately. -/
def both (G : Graph m h) (d D : ℕ) (su sv : Fin h → Word p) : Resource.Batch p m :=
  fun i => (G.decode d D su i, G.decode d D sv i)

theorem both_correct {r : ℝ} (hd : 0 < d) (hr : G.Regular d) (hb : G.Bounded D)
    (he : G.Expands d r) {x : Resource.Batch p m}
    (hu : InRange d r (fun i => (x i).1)) (hv : InRange d r (fun i => (x i).2)) :
    G.both d D (G.sums (fun i => (x i).1)) (G.sums (fun i => (x i).2)) = x := by
  funext i
  rw [both, decode_correct hd hr hb he hu, decode_correct hd hr hb he hv]

end Graph
end LinearQFT.Decoder
