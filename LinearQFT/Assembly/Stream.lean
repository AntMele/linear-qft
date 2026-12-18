import LinearQFT.Assembly.Delivery

/-! All rounds, from initialization to the final discard. -/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Factory Decoder DecodeRAM

def streamTraces (p h w d D : ℕ) (a : Mem) : ℕ → Bool → List Job → Traces
  | 0,b,_ => traceOf (observe (held p h b) (checkOrder p h))
  | B+1,b,r => follow (stepTraces p h w d D a b (r.take (2*h)))
    (streamTraces p h w d D a B (!b) (r.drop (2*h)))

def runTraces (p h w d D : ℕ) (a : Mem) (B : ℕ) (r : List Job) : Traces :=
  follow (fixed (seedTape (bank false 0) (bank false h) p h)) (streamTraces p h w d D a B false r)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {P p h : ℕ}
    {input : Frame A} {l : List (Slot p A)} {r : List Job} {a : Mem}

theorem stream_correct (hl : Aligned input l r) (C : Code h) (w B : ℕ)
    (ht : Tables C.graph a) (b : Bool) :
    Realizes (available p h b) (pool p h) (pair input (held p h b)) input
      (Factory.stream C w B l) (streamTraces p h w C.d C.D a B b r) := by
  induction B generalizing b l r with
  | zero =>
    rw [Factory.stream,streamTraces]
    exact ((Exec.discard (Lists.checks p h)).realizes).finish (return_eq p h b)
  | succ B ih =>
    rw [Factory.stream,streamTraces]
    exact (step_correct (hl.take _) C w ht b).seq (ih (hl.drop _) _)

theorem run_correct (hl : Aligned input l r) (C : Code h) (w B : ℕ) (ht : Tables C.graph a) :
    Realizes (pool p h) (pool p h) input input (Factory.run C w B l)
      (runTraces p h w C.d C.D a B r) :=
  (init_correct input (held_free p h false)).seq (stream_correct hl C w B ht false)

theorem stream_budget (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (hr : ∀ j ∈ r, Job.bounded p j)
    (h w d D : ℕ) (a : Mem) (B : ℕ) (b : Bool) :
    Within P (B*((roundFactor w d+77)*(4*h)*p) + (4*h)*p) (streamTraces p h w d D a B b r) := by
  induction B generalizing b r with
  | zero =>
    rw [streamTraces,zero_mul,zero_add]
    apply Within.all
    intro o
    have hh := observe_budget (P := P) (held p h b) (Lists.checks p h) o
    rw [checks_width] at hh
    exact hh.enlarge (le_of_eq (by ring))
  | succ B ih =>
    rw [streamTraces]
    have hc := step_budget hp h3 h1 (r := r.take (2*h))
      (fun j hj => hr j (List.mem_of_mem_take hj)) h w d D a b
    have htail := ih (r := r.drop (2*h)) (fun j hj => hr j (List.mem_of_mem_drop hj)) (!b)
    exact (hc.seq htail).enlarge (le_of_eq (by ring))

theorem run_budget (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (hr : ∀ j ∈ r, Job.bounded p j)
    (h w d D : ℕ) (a : Mem) (B Q : ℕ) (hb : B*(4*h) ≤ 2*Q+4*h) :
    Within P (factoryGates w d Q (4*h) p + randomBits Q (4*h) p) (runTraces p h w d D a B r) := by
  apply ((Within.one (seed_budget (bank false 0) (bank false h) h hp)).seq
    (stream_budget hp h3 h1 hr h w d D a B false)).enlarge
  have hc := steps_bound w d B Q _ p hb
  have hi := init_bound h p h1
  have ht := Nat.mul_le_mul_right (2*p) hb
  unfold factoryGates stepGates randomBits at *
  nlinarith

end LinearQFT.Assembly
