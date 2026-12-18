import LinearQFT.Assembly.Transfer

/-!
Physical reversal in one pass over the outer pairs. Each pair is
exchanged with three CNOTs. The middle bit of an odd width is unchanged.
-/

namespace LinearQFT.Assembly
open Circuit Equiv

def swapPulse (i j : Wire) : Tape := [.cx i j,.cx j i,.cx i j]

def reversePart (x : Span) (n k : ℕ) :=
  (List.range k).flatMap (fun i => swapPulse (x.get i) (x.get (n-1-i)))

def reverseWord (x : Span) (n : ℕ) := reversePart x n (n/2)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S : Set Wire} {P n k : ℕ}

theorem swap_pulse_correct (i j : Wire) :
    Rev S (pair (one i) (one j)) Prod.swap (swapPulse i j) := by
  apply (((Rev.cx i j).seq ((Rev.cx j i).view (View.comm _ _))).seq (Rev.cx i j)).change
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem swap_bit_correct (x : Frame A) (i j : Pos A) (h : j ≠ i) :
    Rev S x (rewire (Equiv.swap i j)) (swapPulse (x i) (x j)) := by
  apply ((swap_pulse_correct _ _).left _ |>.view (View.two x i j h)).change
  intro z
  apply (splitPair i j h).injective
  rw [apply_symm_apply]
  apply Prod.ext
  · simp
  · funext v
    change atBit z v.val.val = atBit (rewire _ z) v.val.val
    rw [rewire_bit, swap_apply_of_ne_of_ne v.val.property]
    exact fun e => v.property (Subtype.ext e)

noncomputable def mirror (k : ℕ) (z : Word n) : Word n :=
  Reg.enc.symm fun i : Fin n =>
    if i.val < k ∨ i.rev.val < k then atBit z i.rev else atBit z i

noncomputable def reflected (z : Word n) : Word n := Reg.enc.symm fun i : Fin n => atBit z i.rev

theorem mirror_bit (z : Word n) (i : Fin n) (k : ℕ) :
    atBit (mirror k z) i = if i.val < k ∨ i.rev.val < k then atBit z i.rev else atBit z i := by
  unfold mirror atBit
  rw [Equiv.apply_symm_apply]

theorem reflected_bit (z : Word n) (i : Fin n) :
    atBit (reflected z) i = atBit z i.rev := by
  unfold reflected atBit
  rw [Equiv.apply_symm_apply]

theorem reflect_twice (z : Word n) : reflected (reflected z) = z := by
  apply bit_ext
  intro i
  change Fin n at i
  rw [reflected_bit,reflected_bit,Fin.rev_rev]

theorem rev_val (i : Fin n) : i.rev.val = n-1-i.val := rev_position i

theorem mirror_step (z : Word n) (hk : k+1 ≤ n/2) (i : Fin n) (hi : i.val = k) :
    rewire (A := Word n) (Equiv.swap i i.rev) (mirror k z) = mirror (k+1) z := by
  apply bit_ext
  intro j
  change Fin n at j
  rw [rewire_bit,mirror_bit]
  by_cases hj : j = i
  · subst j
    rw [Equiv.swap_apply_left,mirror_bit,Fin.rev_rev]
    simp [hi]; omega
  by_cases hr : j = i.rev
  · subst j
    rw [Equiv.swap_apply_right,mirror_bit,Fin.rev_rev]
    simp [hi]; omega
  simp only [Equiv.swap_apply_def, if_neg hj, if_neg hr]
  rw [mirror_bit]
  have h1 : j.val ≠ i.val := mt Fin.ext hj
  have h2 : j.val ≠ i.rev.val := mt Fin.ext hr
  simp only [rev_val] at h2 ⊢
  split_ifs <;> first | rfl | omega

theorem mirror_done (z : Word n) : mirror (n/2) z = reflected z := by
  apply bit_ext
  intro i
  change Fin n at i
  rw [mirror_bit,reflected_bit]
  split
  · rfl
  · congr 1; apply Fin.ext; simp only [rev_val] at *; omega

theorem partial_correct (x : Span) (hk : k ≤ n/2) :
    Rev S (word x n) (mirror k) (reversePart x n k) := by
  induction k with
  | zero =>
    apply Rev.skip.change
    intro z
    apply bit_ext
    intro i
    change Fin n at i
    rw [mirror_bit]; simp
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have hi : i.val = k := rfl
    have hh : i.rev ≠ i := by
      intro he
      have := congrArg Fin.val he
      rw [rev_val] at this
      omega
    have hc := (ih (by omega)).seq (swap_bit_correct (word x n) i i.rev hh)
    apply (hc.change (fun z => mirror_step z hk i hi)).tape
    simp only [word_at,rev_val,hi,reversePart,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem reverse_correct (x : Span) (n : ℕ) :
    Rev S (word x n) reflected (reverseWord x n) :=
  (partial_correct x (le_refl (n/2))).change mirror_done

theorem reverse_budget (x : Span) (n : ℕ) : Budget P (3*(n/2)) (reverseWord x n) := by
  have hh (i : ℕ) (_ : i ∈ List.range (n/2)) :
      Budget P 3 (swapPulse (x.get i) (x.get (n-1-i))) :=
    ⟨le_rfl,by simp [swapPulse,Precision,Pulse.precision]⟩
  simpa only [List.length_range,Nat.mul_comm] using Budget.loop hh

end LinearQFT.Assembly
