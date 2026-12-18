import LinearQFT.Stream.Delivery

/-!
Interleaving preparation with use. Each recursive call retains only the data
and the two check registers. This argument also applies if the input is
entangled with an arbitrary reference that the consumers cannot access.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Slot

variable {p h w : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def stream (C : Code h) (w : ℕ) : ℕ → List (Slot p A) → Process (A × Checks p h) A
  | 0, _ => readRight _ _
  | B+1, l => (step C w (l.take (2*h))).seq (stream C w B (l.drop (2*h)))

theorem stream_tp (C : Code h) (w B : ℕ) (l : List (Slot p A)) :
    (stream C w B l).TP := by
  induction B generalizing l with
  | zero => exact readRight_tp
  | succ B ih => exact (step_tp _ _ _).seq (ih _)

def run (C : Code h) (w B : ℕ) (l : List (Slot p A)) : Process A A :=
  (init A p h).seq (stream C w B l)

theorem run_tp (C : Code h) (w B : ℕ) (l : List (Slot p A)) :
    (run C w B l).TP := (init_tp _ _).seq (stream_tp _ _ _ _)

theorem run_zero (C : Code h) (w : ℕ) (l : List (Slot p A)) (X : Sq A) :
    (run C w 0 l).act X = X := by
  rw [run, Process.seq_act, init, Process.single_act, append_act, stream,
    discard_right X (seeds_norm _ _)]

theorem run_succ (C : Code h) (w B : ℕ) (l : List (Slot p A)) (X : Sq A) :
    (run C w (B+1) l).act X =
      (((init A p h).seq (step C w (l.take (2*h)))).seq
        (stream C w B (l.drop (2*h)))).act X := by
  rw [run, stream]
  simp only [Process.seq_act]

/-- Every consumer receives one pair of physical registers. Correlations
with the remaining checks are retained until those checks are used. -/
theorem interleaved_error (C : Code h) (hw : alpha w ≤ C.τ/4) (B : ℕ)
    (l : List (Slot p A)) (hl : l.length ≤ B * (2*h)) :
    (run C w B l).DiamondLE (ideal l) (B * roundError p (4*h) (rate C.τ w)) := by
  induction B generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst l
    rw [Nat.cast_zero, zero_mul]
    exact Process.DiamondLE.of_eq fun X => (run_zero C w [] X).trans (ideal_nil X).symm
  | succ B ih =>
    let x := l.take (2*h)
    let y := l.drop (2*h)
    have hx : x.length ≤ 2*h := List.length_take_le _ _
    have hy : y.length ≤ B * (2*h) := by
      rw [Nat.succ_mul] at hl
      simp only [y, List.length_drop]
      omega
    have H := (first_error C hw x hx).seq (Process.DiamondLE.refl (stream C w B y))
      ((init_tp _ _).seq (step_tp _ _ _)) (stream_tp _ _ _ _)
    have J := (Process.DiamondLE.refl (ideal x)).seq (ih y hy) (ideal_tp _) (ideal_tp _)
    rw [add_zero] at H
    rw [zero_add] at J
    have H' : (run C w (B+1) l).DiamondLE ((ideal x).seq (run C w B y))
        (roundError p (4*h) (rate C.τ w)) := by
      refine H.change (run_succ C w B l) ?_
      intro X
      simp only [run, Process.seq_act]
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * roundError _ _ _)]
    refine (H'.triangle J).change (fun _ => rfl) ?_
    intro X
    exact (Process.seq_act _ _ _).trans (ideal_partition l (2*h) X)

end LinearQFT.Factory
