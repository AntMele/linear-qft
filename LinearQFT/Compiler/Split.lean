import LinearQFT.Compiler.Translate

/-! Splitting out a distinguished wire or a pair of wires. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

abbrev ExceptAt {I : Type} (i : I) := { j : I // j ≠ i }

section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_wire (i : I) (A : Type) [Reg A] :
    Wiring (Equiv.piSplitAt i (fun _ => A)) := by
  rintro (j|⟨k,j⟩)
  · exact ⟨(i,j),fun _ => rfl⟩
  · exact ⟨(k.val,j),fun _ => rfl⟩

theorem cut_card (i : I) :
    Fintype.card I = 1 + Fintype.card (ExceptAt i) := by
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
    (Fintype.sum_eq_add_sum_subtype_ne (fun _ : I => (1:ℕ)) i)

def rest (i : I) (x : I → Bool) : ExceptAt i → Bool := fun j => x j.val

def insertBit (i : I) (b : Bool) (x : ExceptAt i → Bool) : I → Bool :=
  (Equiv.piSplitAt i (fun _ => Bool)).symm (b,x)

omit [Fintype I] in
theorem insert_same (i : I) (x : I → Bool) : insertBit i (x i) (rest i x) = x :=
  (Equiv.piSplitAt i (fun _ => Bool)).symm_apply_apply x

omit [Fintype I] in
theorem insert_self (i : I) (b : Bool) (x : ExceptAt i → Bool) :
    insertBit i b x i = b := by simp [insertBit,Equiv.piSplitAt_symm_apply]

omit [Fintype I] in
theorem insert_other (i : I) (b : Bool) (x : ExceptAt i → Bool) (j : ExceptAt i) :
    insertBit i b x j.val = x j := by simp [insertBit,Equiv.piSplitAt_symm_apply,j.property]

end

omit [Reg A] [Reg B] in
theorem measure_entry (V : Sq B) (o : B) (a c : A) (b : B) :
    (measureRight A V).K o a (c,b) = if a = c then V o b else 0 := by
  change ((readRight A B).K o * onRight A V) a (c,b) = _
  rw [readRight_mul,onRight_apply]

theorem Rotations.read_one {P : ℕ} (h : Rotations S P k)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] {V : Sq Bool} (hv : Gates P V g 0) :
    Sim S (measureRight A V) (9*(g+1)) (k*g) := by
  have h₀ : Sim S (Process.single (onRight A V)) (9*g) (k*g) := (h.gates hv).right A
  have hh := h₀.pre (Sim.fixed (Runtime.read A Bool))
  rw [width_bool,add_zero] at hh
  exact hh.mono (by omega) le_rfl

end LinearQFT.Compiler
