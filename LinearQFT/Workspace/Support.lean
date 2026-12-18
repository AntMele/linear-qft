import LinearQFT.Workspace.Frames
import LinearQFT.Control.Script

/-! Each measurement or decoder call adds one row for its body only. -/

namespace LinearQFT.Control
open Resource Factory DecodeRAM

theorem Query.support (q : Query) (s : State) (z : (q.eval s).Reply)
    (i : ℕ) (hi : columns s.width ≤ i) : (q.eval s).save z i = 0 := by
  unfold columns at hi
  cases q with
  | toss p m | check _ p m =>
    exact packed_support (m := min (m.eval s) s.width) _ (by omega)
  | pair =>
    change packPair _ i = 0
    match i with
    | 0 | 1 => omega
    | _+2 => rfl
  | meter =>
    change unitRow _ i = 0
    rw [unitRow,if_neg (by omega)]
  | discard | release => rfl

variable {w k : ℕ} {s : State} {f : State → State → Prop}

theorem FrameBound.sense (ha : FrameBound f) (q : Query) :
    FrameBound (fun s t => ∃ z : (q.eval s).Reply, f (s.push ((q.eval s).save z)) t) := by
  intro k
  obtain ⟨l,hl⟩ := ha (k+1)
  refine ⟨l,?_⟩
  rintro w s t hs ⟨z,hz⟩
  exact hl (hs.push (fun i => ((q.eval s).limit z i).trans_le
    (Nat.pow_le_pow_right (by decide) (q.width s))) (q.support s z)) hz

theorem Resident.decoded (hs : Resident w k s) {p h : ℕ}
    (hp : p ≤ s.width) (hh : h ≤ s.width) (d D : ℕ) :
    Resident w (k+1) (s.decoded p h d D) := by
  apply hs.push
  · intro j
    exact (packed_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hp)
  · intro j hj
    exact packed_support _ (by unfold columns at hj; omega)

theorem FrameBound.decode (ha : FrameBound f) (p h : Term) (d D : ℕ) :
    FrameBound (fun s t =>
      f (s.decoded (min (p.eval s) s.width) (min (h.eval s) s.width) d D) t) := by
  intro k
  obtain ⟨l,hl⟩ := ha (k+1)
  exact ⟨l,fun hs hv => hl (hs.decoded (min_le_right _ _) (min_le_right _ _) d D) hv⟩

/-- Include both arms of conditionals and every iteration. Sequential
segments start with the same stack. -/
def Kernel.live (s t : State) : Kernel → Prop
  | .skip | .emit _ => s = t
  | .seq x y | .test _ x y => x.live s t ∨ y.live s t
  | .forEach n _ a => s = t ∨ ∃ i : Fin (n.eval s), a.live (s.bind i.val) t

theorem Kernel.frame_bound (a : Kernel) : FrameBound (fun s t => a.live s t) := by
  induction a with
  | skip | emit => exact fun k => ⟨k,by intro w s t h e; change s = t at e; exact e ▸ h⟩
  | seq _ _ h g | test _ _ _ h g => exact h.union g
  | forEach n _ _ h => exact (h.counter n).before

def Script.live (s t : State) : Script → Prop
  | .basic x => x.live s t
  | .seq x y | .test _ x y => x.live s t ∨ y.live s t
  | .loop n b => s = t ∨ ∃ i : Fin (n.eval s), b.live (s.bind i.val) t
  | .product x y b => s = t ∨ b.live (s.product x y) t
  | .sense q b =>
    s = t ∨ ∃ z : (q.eval s).Reply, b.live (s.push ((q.eval s).save z)) t
  | .decode p h d D b =>
    s = t ∨ b.live (s.decoded (min (p.eval s) s.width) (min (h.eval s) s.width) d D) t

theorem Script.frame_bound (a : Script) : FrameBound (fun s t => a.live s t) := by
  induction a with
  | basic x => exact x.frame_bound
  | seq _ _ h g | test _ _ _ h g => exact h.union g
  | loop n _ h => exact (h.counter n).before
  | product x y _ h => exact (h.times x y).before
  | sense q _ h => exact (h.sense q).before
  | decode p m d D _ h => exact (h.decode p m d D).before

end LinearQFT.Control
