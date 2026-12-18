import LinearQFT.Control.Plan

/-!
Bounding the length of every intermediate word, including subterms,
loop counters and the two operands of conditional tests. Short permits a
different constant for each fixed syntax tree, never for a new input.
-/

namespace LinearQFT.Control

def Short (f : State → ℕ) :=
  ∀ k, ∃ c : ℕ, ∀ s : State, s.Fits k → f s ≤ c*(s.width+1)

namespace Short
variable {f g : State → ℕ}

theorem mono (hf : Short f) (h : ∀ s, g s ≤ f s) : Short g := by
  intro k
  obtain ⟨c,hc⟩ := hf k
  exact ⟨c,fun s hs => (h s).trans (hc s hs)⟩

theorem width : Short (fun s => s.width+1) :=
  fun _ => ⟨1,fun _ _ => by simp⟩

theorem const (a : ℕ) : Short (fun _ => a) :=
  fun _ => ⟨a,fun _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem add (hf : Short f) (hg : Short g) : Short (fun s => f s+g s) := by
  intro k
  obtain ⟨c,hc⟩ := hf k
  obtain ⟨d,hd⟩ := hg k
  exact ⟨c+d,fun s hs => by rw [add_mul]; exact Nat.add_le_add (hc s hs) (hd s hs)⟩

theorem max (hf : Short f) (hg : Short g) : Short (fun s => Max.max (f s) (g s)) :=
  (hf.add hg).mono (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem scalar (e : Term) : Short (fun s => bits (e.eval s)) :=
  fun k => ⟨k+e.weight,fun _ hs => e.bound hs⟩

theorem bind (hf : Short f) (hg : Short (fun s => bits (g s))) :
    Short (fun s => f (s.bind (g s))) := by
  intro k
  obtain ⟨a,ha⟩ := hg k
  obtain ⟨c,hc⟩ := hf (k+a)
  refine ⟨c,fun s hs => hc _ ?_⟩
  apply (hs.mono (Nat.le_add_right k a)).bind
  exact (ha _ hs).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem row (hf : Short f) (r : State → ℕ → ℕ)
    (hr : ∀ s i, r s i < 2^s.width) :
    Short (fun s => f (s.push (r s))) := by
  intro k
  obtain ⟨c,hc⟩ := hf (k+1)
  refine ⟨c,fun s hs => hc _ ?_⟩
  apply (hs.mono (Nat.le_succ k)).push
  exact fun i => (low_bound _ _ (hr s i)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem each (hf : Short f) (n : Term) :
    Short (fun s => Finset.univ.sup (fun i : Fin (n.eval s) => f (s.bind i.val))) := by
  intro k
  obtain ⟨c,hc⟩ := hf (k+n.weight)
  refine ⟨c,fun s hs => Finset.sup_le ?_⟩
  intro i _
  exact hc _ ((hs.mono (Nat.le_add_right _ _)).bind
    ((bits_mono i.isLt.le).trans (n.bound hs)))

theorem replies (hf : Short f) (q : Query) :
    Short (fun s => Finset.univ.sup
      (fun z : (q.eval s).Reply => f (s.push ((q.eval s).save z)))) := by
  intro k
  obtain ⟨c,hc⟩ := hf (k+1)
  refine ⟨c,fun s hs => Finset.sup_le ?_⟩
  intro z _
  apply hc
  apply (hs.mono (Nat.le_succ k)).push
  intro i
  have he := ((q.eval s).limit z i).trans_le (Nat.pow_le_pow_right (by decide) (q.width s))
  exact (low_bound _ _ he).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Short

def Term.peak (s : State) : Term → ℕ
  | e@(.lit _) => bits (e.eval s)
  | e@(.load i v) => max (bits (e.eval s)) (max (bits i) (v.peak s))
  | e@(.unary _ a) => max (bits (e.eval s)) (a.peak s)
  | e@(.binary _ a b) => max (bits (e.eval s)) (max (a.peak s) (b.peak s))
  | .ite c a b => max (c.peak s) (max (a.peak s) (b.peak s))

theorem Term.short (e : Term) : Short (fun s => e.peak s) := by
  induction e with
  | lit n => exact Short.scalar (.lit n)
  | load i v h => exact (Short.scalar (.load i v)).max ((Short.const (bits i)).max h)
  | unary u a h => exact (Short.scalar (.unary u a)).max h
  | binary u a b ha hb => exact (Short.scalar (.binary u a b)).max (ha.max hb)
  | ite c a b hc ha hb => exact hc.max (ha.max hb)

end LinearQFT.Control
