import LinearQFT.Hardware.Scratch

/-! The only coherent pulses allowed are H, T and CNOT. Reset and computational readout also cost one. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

def allowed : Pulse → Prop
  | .H _ | .cx .. | .reset _ | .read .. => True
  | .rotate _ p z => p = 3 ∧ z = 1
  | .X _ | .coin _ => False

structure Cost (t : Tape) (g : ℕ) : Prop where
  alphabet : ∀ a ∈ t, allowed a
  length : t.length ≤ g

namespace Cost
variable {s t : Tape} {g k : ℕ}

theorem nil : Cost [] 0 := ⟨by simp,le_rfl⟩

theorem single {a : Pulse} (h : allowed a) : Cost [a] 1 := by
  exact ⟨by simpa using h,le_rfl⟩

theorem mono (h : Cost t g) (h' : g ≤ k) : Cost t k :=
  ⟨h.alphabet,h.length.trans h'⟩

theorem append (hs : Cost s g) (ht : Cost t k) : Cost (s ++ t) (g+k) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hs.alphabet a) (ht.alphabet a),?_⟩
  rw [List.length_append]
  exact Nat.add_le_add hs.length ht.length

theorem loop {I : Type} (l : List I) (f : I → Tape) (h : ∀ i, Cost (f i) g) :
    Cost (l.flatMap f) (l.length*g) := by
  induction l with
  | nil => simpa using nil
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact (h i).append ih

theorem clears {A : Type} [Reg A] (x : Frame A) :
    Cost (clear x (order A)) (width A) := by
  constructor
  · intro _ h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    trivial
  · rw [clear,List.length_map,(lists A).length]; exact le_rfl

theorem observes {A : Type} [Reg A] (x : Frame A) (a : A) :
    Cost (observe x (order A) a) (width A) := by
  have he := loop (g := 1) (order A) (fun i => [Pulse.read (x i) (atBit a i)])
    (fun _ => single trivial)
  rw [(lists A).length,mul_one] at he
  exact he

end Cost

end LinearQFT.Hardware
