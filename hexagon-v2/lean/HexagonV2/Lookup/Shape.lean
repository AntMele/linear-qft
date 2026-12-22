import HexagonV2.Lookup.Setup

/-!
# Resource bounds for the blocked table

The table copies contribute one term proportional to the block
length. The sort descriptions contribute another term cubic in
the index width.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- The arithmetic width dominates both the record indices and the
short keys. The copied data may be much wider. -/
structure Shape (q d n u : ℕ) : Prop where
  lower : 2^q ≤ n
  upper : n ≤ 2^u
  short : q+(q+1)+(d+1) ≤ u

def volume (n d u : ℕ) := n*(2^d+(u+1)^3)

namespace Shape

variable (h : Shape q d n u)
include h

theorem positive : 0 < n := lt_of_lt_of_le (by positivity) h.lower

theorem d_le : d ≤ u := by have := h.short; omega
theorem q_le : q+1 ≤ u := by have := h.short; omega

theorem scale : Scale (volume n d u) (u+1) := by
  have hn := h.positive
  refine ⟨by unfold volume; positivity,by omega,?_⟩
  have hu := Nat.pow_le_pow_left (show u+1 ≤ 2^u from Nat.lt_two_pow_self) 3
  rw [← pow_mul] at hu
  have hd : 2^d ≤ 2^(u*3) := Nat.pow_le_pow_right (by decide) (by have := h.d_le; omega)
  have he : 2^d + (u+1)^3 ≤ 2^(u*3+1) := by rw [pow_succ 2 (u*3)]; omega
  apply (Nat.mul_le_mul h.upper he).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit h in
theorem large (n d u : ℕ) : n*2^d ≤ volume n d u :=
  Nat.mul_le_mul_left n (Nat.le_add_right _ _)

omit h in
theorem sort (n d u : ℕ) : n*(u+1)^3 ≤ volume n d u :=
  Nat.mul_le_mul_left n (Nat.le_add_left _ _)

omit h in
theorem small (n d u : ℕ) : n*(u+1) ≤ volume n d u :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (sort n d u)

omit h in
theorem slots (n d u : ℕ) : n ≤ volume n d u :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < u+1)).trans (small n d u)

theorem table : 2^q*2^d ≤ volume n d u :=
  (Nat.mul_le_mul_right _ h.lower).trans (large _ _ _)

theorem counts : 2^q*(q+2) ≤ volume n d u :=
  (Nat.mul_le_mul h.lower (Nat.add_le_add_right h.q_le 1)).trans (small _ _ _)

theorem jobs : width (Jobs q d n) ≤ 1*volume n d u := by
  simp only [Jobs,Requests,Probe,width_table,width_prod,width_word,width_bool,one_mul]
  exact (Nat.mul_le_mul_left _ (by have := h.short; omega : q+(d+1)+1 ≤ u+1)).trans
    (small _ _ _)

theorem tagged : width (Tagged q (q+1) (Probe d) n) ≤ 1*volume n d u := by
  simp only [Tagged,Requests,Probe,width_table,width_prod,width_word,width_bool,one_mul]
  exact (Nat.mul_le_mul_left _ (by have := h.short; omega :
    q+(q+1+(d+1))+1 ≤ u+1)).trans (small _ _ _)

theorem choices : width (Choices n d) ≤ 1*volume n d u := by
  simp only [Choices,Probe,width_array,Fintype.card_fin,width_prod,width_word,width_bool,one_mul]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.d_le 1)).trans (small _ _ _)

theorem segments : width (Segments q d) ≤ 1*volume n d u := by
  simpa only [Segments,width_array,Fintype.card_fin,width_word,one_mul] using h.table

theorem copies : width (Copies q d n) ≤ 2*volume n d u := by
  have ht := h.short
  have hl := large n d u
  have hs := small n d u
  have hn := Nat.mul_le_mul_left n (by omega : 1+(q+1+q) ≤ u+1)
  simp only [Copies,Headers,UnitaryQFT.Preprocessing.Wired.Replicate.Data,
    UnitaryQFT.Preprocessing.Wired.Replicate.Rows,UnitaryQFT.Preprocessing.Wired.Compact.Marks,
    width_prod,width_word,width_array,width_bool,Fintype.card_fin]
  unfold volume at *
  ring_nf at hl hs hn ⊢
  omega

end Shape

variable {N H : ℕ}

omit [Fintype A] [Fintype B] in
theorem Cost.rebase {f : A → B} (h : Cost g d c f) (hg : g ≤ N) (hd : d ≤ H) :
    Cost N H c f := h.comp.mono (Nat.mul_le_mul_left c hg) (Nat.mul_le_mul_left c hd)

omit [Fintype A] [Fintype B] in
theorem Cost.factor {f : A → B} (h : Cost g d c f) (hg : g ≤ b*N) (hd : d ≤ b*H) :
    Cost N H (c*b) f :=
  h.comp.mono (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hg)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd)

omit [Fintype A] [Fintype B] in
theorem Cost.as_cost {f : A → B} (h : Computes f (c*N) (c*H)) : Cost N H c f := h

omit [Fintype A] [Fintype B] in
theorem Cost.of_sort {f : A → B} (h : Computes f (c*n*(u+1)^3) (c*(u+1))) (d : ℕ) :
    Cost (volume n d u) (u+1) c f := by
  rw [mul_assoc] at h
  exact (Cost.as_cost h).rebase (Shape.sort _ _ _) le_rfl

end HexagonV2.Lookup
