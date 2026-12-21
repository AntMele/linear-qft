import UnitaryQFT.Decoder.VoteSyndrome
import UnitaryQFT.Decoder.VoteExample

/-! Composition and gate accounting for a sparse implementation.
The local circuits may use any internal representation. The first
input is the syndrome, and the final output is a bit at each position.
We require the backward step only on the common success event. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT LinearQFT.Circuit Finset Encoding Subword
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {u t k : ℕ} (P : Partitions I)

/-- A forward step computes the next state and saves the flips. A
backward step reads those same flips and the reconstructed parent.
The representation of a residual must agree on adjacent steps. -/
structure Passes (t : ℕ) where
  X : ℕ → Type
  Y : ℕ → Type
  W : ℕ → Type
  [rx : ∀ i, Reg (X i)]
  [ry : ∀ i, Reg (Y i)]
  [rw : ∀ i, Reg (W i)]
  start : (P.Side → Bool) → X 0
  stop : Y 0 → I → Bool
  start_wire : Projection start
  stop_wire : Projection stop
  forward : ∀ u, X u → X (u+1) × W u
  backward : ∀ u, Y (u+1) × W u → Y u
  a : ℕ → ℕ
  b : ℕ → ℕ
  up : ∀ u < t, Computes (forward u) (a (u+1))
  down : ∀ u < t, Computes (backward u) (b (u+1))
  state : ∀ u, Data I (u+1) → X u
  record : ∀ u, P.Slots (u+1) → W u
  restored : ∀ u, Finset I → Y u
  initial : ∀ E, start (indicator (P.sideChecks E)) = state 0 (P.checks E 1)
  terminal : ∀ E, P.bad E t = ∅ → restored t (P.residual E t) = zeros (Y t)
  output : ∀ E, stop (restored 0 E) = indicator E
  next : ∀ u < t, ∀ E, forward u (state u (P.checks (P.residual E u) (u+1))) =
    (state (u+1) (P.checks (P.residual E (u+1)) (u+2)),
      record u (P.toRecords (u+1) (P.checks (P.residual E u) (u+1))))
  previous : ∀ u < t, ∀ E, P.bad E t = ∅ →
    backward u (restored (u+1) (P.residual E (u+1)),
      record u (P.toRecords (u+1) (P.checks (P.residual E u) (u+1)))) =
        restored u (P.residual E u)

attribute [instance] Passes.rx Passes.ry Passes.rw

variable {P}
namespace Passes
variable (F : P.Passes t)

def run : (u : ℕ) → ℕ → F.X u → F.Y u
  | u, 0, _ => zeros (F.Y u)
  | u, n+1, x =>
    let z := F.forward u x
    F.backward u (run (u+1) n z.1,z.2)

theorem run_eq {E : Finset I} (h : P.bad E t = ∅) {n : ℕ} (hn : u+n = t) :
    F.run u n (F.state u (P.checks (P.residual E u) (u+1))) =
      F.restored u (P.residual E u) := by
  induction n generalizing u with
  | zero =>
    rw [Nat.add_zero] at hn
    subst u
    exact (F.terminal E h).symm
  | succ n ih =>
    rw [run,F.next u (by omega)]
    simp only [ih (show u+1+n = t by omega)]
    exact F.previous _ (by omega) _ h

def cost (u : ℕ) := F.a u + F.b u

theorem run_cost {n : ℕ} (hn : u+n = t) :
    Computes (F.run u n) (∑ i ∈ Icc (u+1) t, F.cost i) := by
  induction n generalizing u with
  | zero =>
    rw [Nat.add_zero] at hn
    subst u
    rw [Icc_eq_empty (by omega),sum_empty]
    exact Computes.proj (Projection.const (zeros (F.Y t)))
  | succ n ih =>
    have hx := (ih (show u+1+n = t by omega)).pre (Projection.fst (B:=F.W u))
    have hh := ((F.up u (by omega)).seq (hx.pair (Computes.proj Projection.snd))).seq
      (F.down u (by omega))
    have he : Icc (u+1) t = insert (u+1) (Icc (u+1+1) t) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [he,sum_insert (by simp)]
    exact hh.mono (by unfold cost; omega)

def decoder (x : P.Side → Bool) := F.stop (F.run 0 t (F.start x))

theorem decoder_cost :
    Computes F.decoder (∑ i ∈ Icc 1 t, F.cost i) :=
  ((F.run_cost (Nat.zero_add t)).pre F.start_wire).map F.stop_wire

theorem decoder_eq {E : Finset I} (h : P.bad E t = ∅) :
    F.decoder (indicator (P.sideChecks E)) = indicator E := by
  unfold decoder
  rw [F.initial]
  change F.stop (F.run 0 t (F.state 0 (P.checks (P.residual E 0) 1))) = _
  rw [F.run_eq h (Nat.zero_add _)]
  exact F.output _

end Passes
end UnitaryQFT.Voting.Partitions
