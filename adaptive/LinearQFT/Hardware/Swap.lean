import LinearQFT.Hardware.Alphabet
import LinearQFT.Assembly.Reverse

/-! Exchange two equally sized frames one bit at a time. Each pair of bits costs exactly three CNOTs. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A : Type} [Reg A]

def chooseBits (l : List (Pos A)) (x y : A) :=
  Reg.enc.symm fun i => if i ∈ l then atBit y i else atBit x i

theorem chosen (l : List (Pos A)) (x y : A) (i : Pos A) :
    atBit (chooseBits l x y) i = if i ∈ l then atBit y i else atBit x i := by
  rw [atBit,chooseBits,Equiv.apply_symm_apply]

def switch (l : List (Pos A)) (v : A × A) :=
  (chooseBits l v.1 v.2,chooseBits l v.2 v.1)

theorem switch_step (l : List (Pos A)) (i : Pos A) (h : i ∉ l) (v : A × A) :
    rewire (A := A×A) (Equiv.swap (Sum.inl i) (Sum.inr i)) (switch l v) = switch (i::l) v := by
  apply bit_ext
  rintro (j|j) <;> rw [rewire_bit] <;> by_cases he : j = i
  all_goals simp [switch,Equiv.swap_apply_def,chosen,h,he]
  · split
    · next eq => exact False.elim (he (Sum.inl.inj eq))
    · simp [chosen]
  · split
    · next eq => exact False.elim (he (Sum.inr.inj eq))
    · simp [chosen]

def swaps (x y : Frame A) (l : List (Pos A)) :=
  l.reverse.flatMap fun i => swapPulse (x i) (y i)

theorem swaps_cost (x y : Frame A) : Cost (swaps x y (order A)) (3*width A) := by
  have he := Cost.loop (g := 3) (order A).reverse (fun i => swapPulse (x i) (y i))
    (fun _ => ⟨by simp [swapPulse,allowed],le_rfl⟩)
  rw [List.length_reverse,(lists A).length,mul_comm] at he
  exact he

variable [Fintype A] [DecidableEq A] {S : Set Wire}

theorem swaps_correct (x y : Frame A) (l : List (Pos A)) (h : l.Nodup) :
    Rev S (pair x y) (switch l) (swaps x y l) := by
  induction l with
  | nil =>
    apply Rev.skip.change
    intro w
    apply bit_ext
    rintro (i|i) <;> simp [switch,chosen]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have hc := swap_bit_correct (S := S) (pair x y) (Sum.inl i) (Sum.inr i) (by simp)
    have hstep := ((ih hl).seq hc).change (switch_step _ _ hi)
    simpa [swaps] using hstep

theorem swap_frames (x y : Frame A) :
    Emit S (pair x y) (perm (Equiv.prodComm A A)) (swaps x y (order A)) := by
  apply (swaps_correct x y _ (lists A).1).permute
  intro v
  apply bit_ext
  rintro (i|i) <;> simp [switch,chosen,(lists A).2]

end LinearQFT.Hardware
