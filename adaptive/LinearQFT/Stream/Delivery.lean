import LinearQFT.Stream.Consumer

/-!
Comparison of the initial round, including delivery of some or all of its
output to a consumer. The comparison process acts on the data, then initializes
a new *independent* set of checks. The actual circuit only initializes checks
at the very beginning.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Matrix Decoder Slot

variable {p h w : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def init (A : Type) [DecidableEq A] (p h : ℕ) : Process A (A × Checks p h) :=
  Process.single (appendKet A (seeds p h))

theorem init_tp (p h : ℕ) : (init A p h).TP :=
  Process.TP.single (append_iso (seeds_norm _ _))

def start (A : Type) [Fintype A] [DecidableEq A]
    (F : Process (Checks p h) (Wires p (4*h))) : Process A (A × Wires p (4*h)) :=
  (init A p h).seq (F.afterLeft A)

theorem start_tp {F : Process (Checks p h) (Wires p (4*h))} (hf : F.TP) :
    (start A F).TP := (init_tp _ _).seq (hf.afterLeft _)

theorem start_act (F : Process (Checks p h) (Wires p (4*h))) (X : Sq A) :
    (start A F).act X = tensor X (F.act (pureState (seeds p h))) := by
  rw [start, Process.seq_act, init, Process.single_act, append_act, Process.act_right]

def idealStart (A : Type) [DecidableEq A] (p h : ℕ) : Process A (A × Wires p (4*h)) :=
  Process.single (appendKet A (clean p (4*h)))

theorem idealStart_tp (p h : ℕ) : (idealStart A p h).TP :=
  Process.TP.single (append_iso (clean_norm _ _))

theorem start_error (C : Code h) (hw : alpha w ≤ C.τ/4) (p : ℕ) :
    (start A (round C p w)).DiamondLE (idealStart A p h)
      (roundError p (4*h) (rate C.τ w)) := by
  let F := fun x : Batch p (4*h) => start A (component C x)
  have he (x : Batch p (4*h)) (hx : good (C.τ/2) x) (X : Sq A) :
      (F x).act X = (idealStart A p h).act X := by
    unfold F
    rw [start_act, component_correct C x (good_correctable C x hx),
      idealStart, Process.single_act, append_act]
  refine ((Process.mix_error (batchLaw p w (4*h)) F _ (good (C.τ/2)) (idealStart_tp _ _)
    (fun x => start_tp (component_tp C x)) he).mono (batch_estimate C hw p)).change ?_ (fun _ => rfl)
  intro X
  rw [start_act, round_ensemble, tensor_average, Process.mix_act]
  simp only [F, start_act]

def unpack (A : Type) [Fintype A] [DecidableEq A] (p h : ℕ) :
    Process (A × Wires p (4*h)) ((A × Wires p (2*h)) × Checks p h) :=
  ((Process.single (perm (splitBatch p h))).afterLeft A).seq
    (Process.single (perm (Equiv.prodAssoc _ _ _).symm))

theorem unpack_tp (p h : ℕ) : (unpack A p h).TP :=
  ((Process.TP.single (perm_iso _)).afterLeft A).seq (Process.TP.single (perm_iso _))

theorem unpack_clean (X : Sq A) (p h : ℕ) :
    (unpack A p h).act (tensor X (pureState (clean p (4*h)))) =
      tensor (tensor X (pureState (clean p (2*h)))) (pureState (seeds p h)) := by
  rw [unpack, Process.seq_act, Process.act_right, Process.single_act (perm (splitBatch p h)),
    pure_evolve, clean_batch, ← pair_state, unassoc_tensor]

def deliver (h : ℕ) (l : List (Slot p A)) :
    Process (A × Wires p (4*h)) (A × Checks p h) :=
  (unpack A p h).seq ((feed (2*h) l).withRef (Checks p h))

theorem deliver_tp (h : ℕ) (l : List (Slot p A)) : (deliver h l).TP :=
  (unpack_tp _ _).seq ((feed_tp _ _).withRef _)

theorem deliver_clean (l : List (Slot p A)) (hl : l.length ≤ 2*h) (X : Sq A) :
    ((idealStart A p h).seq (deliver h l)).act X =
      ((ideal l).seq (init A p h)).act X := by
  rw [Process.seq_act, idealStart, Process.single_act, append_act, deliver, Process.seq_act,
    unpack_clean, Process.seq_act, Process.act_tensor, feed_clean _ _ hl,
    init, Process.single_act, append_act]

def step (C : Code h) (w : ℕ) (l : List (Slot p A)) :
    Process (A × Checks p h) (A × Checks p h) :=
  ((round C p w).afterLeft A).seq (deliver h l)

theorem step_tp (C : Code h) (w : ℕ) (l : List (Slot p A)) : (step C w l).TP :=
  ((round_tp C p w).afterLeft _).seq (deliver_tp _ _)

theorem first_error (C : Code h) (hw : alpha w ≤ C.τ/4) (l : List (Slot p A))
    (hl : l.length ≤ 2*h) :
    ((init A p h).seq (step C w l)).DiamondLE ((ideal l).seq (init A p h))
      (roundError p (4*h) (rate C.τ w)) := by
  have E := (start_error (A := A) C hw p).seq (Process.DiamondLE.refl (deliver h l))
    (start_tp (round_tp C p w)) (deliver_tp _ _)
  rw [add_zero] at E
  refine E.change ?_ (deliver_clean l hl)
  intro X
  simp only [step, start, Process.seq_act]

end LinearQFT.Factory
