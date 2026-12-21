import UnitaryQFT.Decoder.VoteRecords
import UnitaryQFT.Decoder.SumBound

/-! We update just the syndrome in the forward pass. The backward pass
uses only the recorded flips. Together the records need linear space.
The size of the circuit translating records between colors is separate
from the storage bound. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT Finset Subword Encoding
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {s u v t k : ℕ} (P : Partitions I)

abbrev Data (I : Type) (u : ℕ) := Color → I → Check u

def toRecords (u : ℕ) (S : Data I u) : P.Slots u :=
  let votes := fun i => univ.filter (fun c => S c i = (1,P.addr u c i))
  P.store u (univ.filter fun i => 5 ≤ (votes i).card) (fun i => least (votes i))

theorem toRecords_eq (E : Finset I) (u : ℕ) :
    P.expand u (P.toRecords u (P.checks E u)) = P.flips u E := by
  simp only [toRecords,checks_report]
  exact P.expand_store (P.flips_fit _ _)

/-- Subtract the flips from the current checks, then combine the
children's parity and locator pairs to obtain the checks of the parent. -/
def carry (D : P.Refinement) (u : ℕ) (S : Data I (u+1)) : Data I (u+2) :=
  let Z := P.expand (u+1) (P.toRecords (u+1) S)
  fun c i => ∑ j ∈ D.children u c i, D.lift u c i j (S c j + P.checks Z (u+1) c j)

theorem carry_eq (D : P.Refinement) (E : Finset I) (u : ℕ) :
    P.carry D u (P.checks (P.residual E u) (u+1)) =
      P.checks (P.residual E (u+1)) (u+2) := by
  funext c i
  rw [← D.merge_eq,Refinement.merge]
  simp only [carry,toRecords_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [D.merge_eq,← P.checks_xor]
  rfl

def forward (D : P.Refinement) (S : Data I 1) : (u : ℕ) → Data I (u+1)
  | 0 => S
  | u+1 => P.carry D u (forward D S u)

theorem forward_eq (D : P.Refinement) (E : Finset I) (u : ℕ) :
    P.forward D (P.checks E 1) u = P.checks (P.residual E u) (u+1) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [forward,ih,carry_eq]

def reconstruct (D : P.Refinement) (S : Data I 1) (t : ℕ) :=
  P.expand 1 (P.backward t (fun u => P.toRecords (u+1) (P.forward D S u)) 0 t)

theorem reconstruct_eq (D : P.Refinement) {E : Finset I} (good : P.bad E t = ∅) :
    P.reconstruct D (P.checks E 1) t = E := by
  refine P.backward_eq D good _ ?_ (n:=t) (u:=0) (Nat.zero_add _)
  intro u _
  rw [forward_eq,toRecords_eq]

/-- With the correct checks, the difference at the first scale is
the error syndrome for every transmitted message. -/
def viaSyndrome (D : P.Refinement) (S : Data I 1) (Y : Finset I) (t : ℕ) : Finset I :=
  Y ∆ P.reconstruct D (S + P.checks Y 1) t

theorem syndrome_correct (D : P.Refinement) {E : Finset I} (good : P.bad E t = ∅)
    (X : Finset I) : P.viaSyndrome D (P.checks X 1) (X ∆ E) t = X := by
  have he : P.checks X 1 + P.checks (X ∆ E) 1 = P.checks E 1 := by
    funext c i
    rw [Pi.add_apply,Pi.add_apply,← P.checks_xor]
    simp
  rw [viaSyndrome,he,P.reconstruct_eq D good]
  simp

theorem syndrome_failure (D : P.Refinement) {m : Mate I} (sep : P.Separated m t)
    (Q : I → Law Bool) (hp : ∀ i, (Q i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) :
    (independent Q).prob (fun e => ∃ X : Finset I,
      P.viaSyndrome D (P.checks X 1) (X ∆ support e) t ≠ X) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  apply group_failure (moves:=P.moves) (fun u i => P.moves_le _ i) Q hp hk ht
  rintro e ⟨X,hX⟩
  have hne : P.bad (support e) t ≠ ∅ :=
    fun h => hX (P.syndrome_correct D h X)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨S,hS,hc,he,_⟩ := P.bad_tree m sep le_rfl hi
    (F:=∅) (by simp)
  exact ⟨i,S,hS,hc,fun j hj => (mem_filter.mp (he hj)).2⟩

def slotBits (u : ℕ) := ∑ c : Color, Fintype.card (P.Layers u c) * (1+8*u)

theorem slotBits_bound :
    ∃ C : ℕ, ∀ t, (∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) →
      ∑ u ∈ Icc 1 t, P.slotBits u ≤ C * Fintype.card I := by
  obtain ⟨C,hC⟩ := decoder_sum
  refine ⟨9*C,fun t hb => ?_⟩
  unfold slotBits
  rw [sum_comm]
  have hi (c : Color) : ∑ u ∈ Icc 1 t, Fintype.card (P.Layers u c) * (1+8*u) ≤
      C * Fintype.card I := by
    apply hC t (Fintype.card I)
    intro u hu
    calc
      _ ≤ Fintype.card (P.Layers u c) * (1+8*u) * 2^(8*u) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left 8 (Nat.div_le_self _ _)))
      _ = Fintype.card I * (1+8*u) := by
        rw [mul_right_comm,P.layer_count c (hb u (mem_Icc.mp hu).2 c)]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ ∑ _ : Color, C*Fintype.card I := sum_le_sum fun c _ => hi c
    _ = _ := by simp [Color,Nat.mul_assoc]

end UnitaryQFT.Voting.Partitions
