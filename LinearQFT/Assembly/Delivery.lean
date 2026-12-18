import LinearQFT.Assembly.Jobs

/-!
Physical handoff to the QFT circuit. A partial batch is handled by
measuring and releasing the unused positions, so no successful
decoding or complete final batch is required.
-/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Factory Resource Slot Decoder DecodeRAM

def discardGroup (p k : ℕ) (x : Row) : Traces :=
  traceOf (observe (group x p k) (groupOrder p k))

def feedTraces (p : ℕ) : ℕ → Row → List Job → Traces
  | 0,x,_ => discardGroup p 0 x
  | k+1,x,[] => discardGroup p (k+1) x
  | k+1,x,j::r => follow (j.traces p (x 0)) (feedTraces p k (tail x) r)

def stepTraces (p h w d D : ℕ) (a : Mem) (b : Bool) (r : List Job) : Traces :=
  follow (roundTraces (bundleRow h (!b)) (bank b 0) (bank b h) p h w d D a)
    (feedTraces p (2*h) payload r)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S : Set Wire} {P p h : ℕ}
    {input : Frame A} {l : List (Slot p A)} {r : List Job} {a : Mem}

theorem discard_group_correct (x : Row) (k : ℕ) :
    Realizes S (S ∪ Set.range (group x p k)) (pair input (group x p k)) input
      (readRight A (Wires p k)) (discardGroup p k x) :=
  (Exec.discard (Lists.group p k)).realizes

theorem feed_correct (hw : work p ⊆ S) (hl : Aligned input l r) (k : ℕ) (x : Row) :
    Realizes S (S ∪ Set.range (group x p k)) (pair input (group x p k)) input
      (feed k l) (feedTraces p k x r) := by
  induction k generalizing S x r l with
  | zero =>
    rw [feed,feedTraces]
    exact discard_group_correct x 0
  | succ k ih =>
    cases hl with
    | nil =>
      rw [feed,feedTraces]
      exact discard_group_correct x (k+1)
    | @cons s j l r hs ht =>
      rw [feed,feedTraces]
      have h1 := (hs.use hw (x 0)).left (group (tail x) p k)
      have h2 := ih (S := S ∪ Set.range (cell (x 0) p)) (hw.trans Set.subset_union_left) ht (tail x)
      refine (pop_correct input p k x).skip ((h1.seq h2).finish ?_)
      rw [(pop_view p k x).same,pair_range,Set.union_assoc]

theorem deliver_correct (hw : work p ⊆ S) (hl : Aligned input l r) (h : ℕ) (b : Bool) :
    Realizes S (S ∪ Set.range (group payload p (2*h)))
      (pair input (group (bundleRow h b) p (4*h))) (pair input (held p h b))
      (deliver h l) (feedTraces p (2*h) payload r) :=
  (unpack_correct input p h payload (bank b 0) (bank b h)).skip
    ((feed_correct hw hl (2*h) payload).left (held p h b))

theorem step_correct (hl : Aligned input l r) (C : Code h) (w : ℕ) (ht : Tables C.graph a)
    (b : Bool) : Realizes (available p h b) (available p h (!b))
      (pair input (held p h b)) (pair input (held p h (!b))) (Factory.step C w l)
      (stepTraces p h w C.d C.D a b r) := by
  have hc := (round_correct (work_arithmetic (Set.Subset.refl _)) (bundleRow h (!b))
    (bank b 0) (bank b h) C w ht (bundle_good p h (!b))).right input
  refine (hc.seq (deliver_correct Set.subset_union_left hl h (!b))).finish ?_
  rw [available_eq,Bool.not_not]; rfl

theorem discard_group_budget (p k : ℕ) (x : Row) : Within P (k*(150*p)) (discardGroup p k x) := by
  apply Within.all
  intro o
  have hh := observe_budget (P := P) (group x p k) (Lists.group p k) o
  rw [wires_width] at hh
  exact hh.enlarge (Nat.mul_le_mul_left k (by omega))

theorem feed_budget (hp : p ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (hr : ∀ j ∈ r, Job.bounded p j)
    (k : ℕ) (x : Row) : Within P (k*(150*p)) (feedTraces p k x r) := by
  induction k generalizing x r with
  | zero => rw [feedTraces]; exact discard_group_budget p 0 x
  | succ k ih =>
    cases r with
    | nil => rw [feedTraces]; exact discard_group_budget _ _ _
    | cons j r =>
      rw [feedTraces,Nat.succ_mul,Nat.add_comm]
      exact (Job.budget hp h3 h1 (hr j (by simp)) _).seq
        (ih (fun i hi => hr i (by simp [hi])) _)

theorem step_budget (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (hr : ∀ j ∈ r, Job.bounded p j)
    (h w d D : ℕ) (a : Mem) (b : Bool) :
    Within P ((roundFactor w d+77)*(4*h)*p) (stepTraces p h w d D a b r) :=
  ((round_budget _ _ _ hp h3 h1 h w d D a).seq
    (feed_budget (by omega : p ≤ P) h3 h1 hr (2*h) payload)).enlarge (le_of_eq (by ring))

end LinearQFT.Assembly
