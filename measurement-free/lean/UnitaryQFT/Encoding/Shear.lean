import UnitaryQFT.Encoding.Network

/-! A reversible encoder adds the computed words into arbitrary target
registers. All temporary qubits are returned to zero, so the resulting
matrix equality holds on entangled inputs as well. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X J I : Type} [Reg X] [Fintype X] [DecidableEq X]
  [Fintype J] [DecidableEq J] {s : ℕ}

theorem projected_at (i : J) {p : X → Word s} (hp : Projection p) :
    Reversible 3 (fun z : X × (J → Word s) =>
      (z.1, Function.update z.2 i (z.2 i + p z.1))) (45*s+1) (s+1) := by
  have hw := ((Wiring.refl X).prod (Wiring.split i (Word s))).trans (Wiring.assoc _ _ _).symm
  apply (((projected_add le_rfl hp).left _).view hw).change
  rintro ⟨x,y⟩
  exact Prod.ext rfl (split_update y i _)

theorem projected_targets (S : Finset J) {p : X → J → Word s} (hp : Projection p) :
    Reversible 3 (fun z : X × (J → Word s) =>
      (z.1,fun j => z.2 j + if j ∈ S then p z.1 j else 0)) (S.card * (45*s+1)) (s+1) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, if_false, add_zero, card_empty, zero_mul]
    exact Reversible.skip.mono le_rfl (Nat.zero_le _)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    apply ((ih.seq (projected_at i ((projAt i).comp hp))).mono le_rfl (max_self _).le).change
    rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

def shear (f : X → J → Word s) := useOn (fun x y => y + f x)

def unshear (f : X → J → Word s) := useOn (fun x y => y - f x)

/-- A bound for both the number of gates and the scratch width. -/
def shearBudget (s c r : ℕ) := r*(45*s+1) + (s+1) + c * addBudget s

theorem shear_of_compute {f : X → J → Word s} {c : ℕ} (h : Computes f (c * addBudget s)) :
    let b := shearBudget s c (Fintype.card J)
    Reversible 3 (shear f) b b := by
  apply h X id (Projection.self X) (J → Word s) (fun _ q y => y + q)
    (Fintype.card J * (45*s+1) + (s+1))
  intro D _ _ _ _ q _ hq
  have hc := projected_targets univ hq
  rw [card_univ] at hc
  apply (hc.mono (by omega) (by omega)).change
  rintro ⟨x,y⟩
  simp [useOn]
  rfl

theorem unshear_of_compute {f : X → J → Word s} {c : ℕ} (h : Computes f (c * addBudget s)) :
    let b := shearBudget s c (Fintype.card J)
    Reversible 3 (unshear f) b b := by
  apply (shear_of_compute h).inverse
  intro z
  simp [shear,unshear,useOn]

variable [Fintype I] [DecidableEq I]

theorem network_gates {A : Matrix J I ℤ} {c : ℕ} (h : Network A c) (s : ℕ) :
    let b := shearBudget s c (Fintype.card J)
    Gates 3 (move (shear (applyWords (s := s) A))) b b ∧
    Gates 3 (move (unshear (applyWords (s := s) A))) b b :=
  ⟨(shear_of_compute (network h s)).gate, (unshear_of_compute (network h s)).gate⟩

end UnitaryQFT.Encoding
