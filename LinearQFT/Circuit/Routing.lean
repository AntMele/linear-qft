import LinearQFT.Circuit.Choi
import LinearQFT.Implementation.Schedule

/-!
Physical wire permutations. Swapping two bits uses three CNOTs. Fixing one
displaced position at a time bounds the number of swaps by the register width.
-/

noncomputable section
namespace LinearQFT.Circuit
open Equiv Equiv.Perm Finset Resource

variable {A : Type} [Reg A] {P : ℕ}

def rewire (r : Perm (Pos A)) (x : A) := Reg.enc.symm fun j => atBit x (r j)

@[simp] theorem rewire_bit (r : Perm (Pos A)) (x : A) (j : Pos A) :
    atBit (rewire r x) j = atBit x (r j) := by
  simp [rewire, atBit]

theorem swap_cost : Reversible P (Prod.swap : Bool × Bool → Bool × Bool) 3 0 := by
  apply ((Reversible.cnot.seq (Reversible.cnot.view (Wiring.comm _ _))).seq
    Reversible.cnot).change
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

variable [Fintype A] [DecidableEq A]

theorem swap_bits (i j : Pos A) (h : j ≠ i) :
    Reversible P (rewire (Equiv.swap i j)) 3 0 := by
  apply (swap_cost.left _ |>.view (Wiring.pair i j h)).change
  intro x
  apply (splitPair i j h).injective
  rw [apply_symm_apply]
  apply Prod.ext
  · simp
  · funext k
    change atBit x k.val.val = atBit (rewire _ x) k.val.val
    rw [rewire_bit, swap_apply_of_ne_of_ne k.val.property]
    exact fun e => k.property (Subtype.ext e)

omit [Fintype A] [DecidableEq A] in
theorem fewer (r : Perm (Pos A)) {i : Pos A} (hi : r i ≠ i) :
    (Equiv.swap i (r i) * r).support.card < r.support.card := by
  apply card_lt_card
  have hs : (Equiv.swap i (r i) * r).support ⊆ r.support := by
    intro j hj
    rw [mem_support, Perm.mul_apply] at hj
    rw [mem_support]
    intro he
    have hu : j ≠ r i := by
      intro h
      exact hi (r.injective (he.trans h) ▸ h.symm)
    exact hj (by rw [he, swap_apply_of_ne_of_ne (by rintro rfl; contradiction) hu])
  exact (ssubset_iff_of_subset hs).mpr ⟨i,mem_support.mpr hi, by simp⟩

theorem rewire_cost (r : Perm (Pos A)) :
    Reversible P (rewire r) (3*r.support.card) 0 := by
  induction r using WellFounded.induction
    (measure (fun f : Perm (Pos A) => f.support.card)).wf with
  | h r ih =>
    by_cases h : ∀ i, r i = i
    · apply (Reversible.skip.mono (Nat.zero_le _) le_rfl).change
      exact fun x => bit_ext (fun j => by simp [h])
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have hs := fewer r hi
    have ht := (swap_bits i (r i) hi (P := P)).seq (ih (Equiv.swap i (r i) * r) hs)
    apply (ht.mono (by omega) le_rfl).change
    intro x; exact bit_ext (fun j => by simp)

theorem routing_cost {e : A ≃ A} (h : Wiring e) : Gates P (perm e) (3*width A) 0 := by
  obtain ⟨r,hr⟩ := h.positions
  apply ((rewire_cost r).mono (Nat.mul_le_mul_left 3 (card_le_univ _)) le_rfl).permute
  exact fun x => bit_ext (fun j => (rewire_bit _ _ _).trans (hr x j).symm)

theorem output_wiring {b n L : ℕ} (s : Blocks.Layout b n L) : Wiring s.routing := by
  induction s with
  | last => exact Wiring.refl _
  | more _ _ ih =>
    exact (Wiring.join _ _).symm.trans (((Wiring.refl _).prod ih).trans (Wiring.out _ _))

theorem output_cost {b n L : ℕ} (s : Blocks.Layout b n L) :
    Gates P (perm s.routing) (3*n) 0 := by
  simpa only [width_word] using routing_cost (P := P) (output_wiring s)

theorem exchange_cost (p m : ℕ) :
    Gates P (Factory.exchange p m) (m*(3*(p+p))) 0 :=
  Gates.array _ (fun _ => by
    simpa only [width_prod, width_word] using
      routing_cost (P := P) (Wiring.comm (Word p) (Word p)))

end LinearQFT.Circuit
