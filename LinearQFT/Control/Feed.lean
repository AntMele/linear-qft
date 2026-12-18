import LinearQFT.Control.Job

/-!
Run just the jobs still needed from this batch. The unused cells
are read out by a single scan starting at the first unused address.
-/

noncomputable section
namespace LinearQFT.Control
open Assembly Blocks

def dispatch (p : ℕ) (x : Row) (l : List Job) :=
  chain l.length (fun j => (l.get j).traces p (x j.val))

theorem dispatch_cons (p : ℕ) (x : Row) (j : Job) (l : List Job) :
    dispatch p x (j::l) = follow (j.traces p (x 0)) (dispatch p (tail x) l) := by
  simp only [dispatch,List.length_cons,chain]
  rfl

theorem dispatch_eq (p : ℕ) (x : Row) (l : List Job) (k : ℕ) (hk : l.length ≤ k) :
    feedTraces p k x l = follow (dispatch p x l)
      (discardGroup p (k-l.length) (fun i => x (l.length+i))) := by
  induction l generalizing k x with
  | nil =>
    cases k <;> simp [feedTraces,dispatch,chain,follow_nil]
  | cons j l ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hh : l.length ≤ k := by simpa using hk
      rw [feedTraces,dispatch_cons,ih (tail x) k hh,follow_assoc]
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub]
      have he : (fun i => tail x (l.length+i)) = fun i => x (l.length+1+i) := by
        funext i; rw [tail]; congr 1; omega
      rw [he]

def chunk (k i : ℕ) (l : List Job) := (l.drop i).take k

variable {b n L : ℕ}
theorem chunk_length (s : Layout b n L) (k i : ℕ) :
    (chunk k i (jobs data s)).length = min k (copies L-i) := by
  simp [chunk,job_count]

theorem chunk_get (s : Layout b n L) (k i : ℕ)
    (j : Fin (chunk k i (jobs data s)).length) :
    (chunk k i (jobs data s)).get j = atJob data b n (i+j.val) := by
  rw [List.get_eq_getElem]
  simp only [chunk,List.getElem_take,List.getElem_drop]
  exact job_eq _ _ _ _

variable {X : Type} {s : Scope X} {b n k i L : X → ℕ}

theorem Drives.feed (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hk : Known s k) (hi : Known s i) (hq : Known s (fun a => copies (L a)))
    (hw : ∀ a, 2*b a ≤ (s a).width) (h3 : ∀ a, 3 ≤ (s a).width)
    (hr : ∀ a, k a ≤ (s a).width) :
    Drives s (fun a => feedTraces (2*b a) (k a) payload (chunk (k a) (i a) (jobs data (l a))))
      (fun a => k a*(2*b a+1)) := by
  let r := fun a => chunk (k a) (i a) (jobs data (l a))
  let m := fun a => (r a).length
  have hm : Known s m := (hk.min (hq.sub hi)).change (fun a => (chunk_length (l a) _ _).symm)
  have he (a : X) : m a ≤ k a := by
    dsimp [m,r]
    rw [chunk_length]
    exact min_le_left _ _
  have hx := RowArgs.payload s
  have hh := indexed (hx.entries m) (hb.inside m) (hn.inside m)
    ((hi.inside m).add (Known.index s m)) (fun j => hw j.1) (fun j => h3 j.1)
  have ht := each (g := fun a => 2*b a) hm hh
  have hu : Drives s (fun a => dispatch (2*b a) payload (r a)) (fun a => k a*(2*b a+1)) := by
    apply (ht.mono (h := fun a => k a*(2*b a+1)) (fun a => Nat.mul_le_mul_right _ (he a))).change
    intro a
    apply congrArg (chain (m a))
    funext j
    rw [chunk_get]
  have hv := input (Queries.discard (hx.skip hm) hb.double (hk.sub hm) hw
    (fun a => (Nat.sub_le _ _).trans (hr a)))
  apply (hu.thenDo (hv.mono (fun a => Nat.mul_le_mul_right _ (Nat.sub_le _ _)))).change
  exact fun a => (dispatch_eq (2*b a) payload (r a) _ (he a)).symm

end LinearQFT.Control
