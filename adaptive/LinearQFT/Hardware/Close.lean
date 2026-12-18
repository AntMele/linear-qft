import LinearQFT.Hardware.Branch

/-! When all continuations finish on the same wires, the full computation is an ordinary addressed execution. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

namespace Paths
variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Set Wire} {x : Frame A} {F : Process A B} {T : F.Outcome → Set Wire}
  {y : F.Outcome → Frame B} {t : F.Outcome → Tape}

theorem close (h : Paths S x F T y t) {G : F.Outcome → Process B C}
    {R : Set Wire} {z : Frame C} {u : ∀ i, (G i).Outcome → Tape}
    (k : ∀ i, Exec (T i) R (y i) z (G i) (u i)) :
    Exec S R x z (F.bind G) (fun o => t o.1 ++ u o.1 o.2) := by
  induction h generalizing C with
  | fixed he => exact he.bind k
  | @bind A B E _ _ _ _ _ _ _ _ _ S x F H T y t P w v _ _ ih ih' =>
    let L (i : F.Outcome) := (H i).bind fun j => G ⟨i,j⟩
    let l (i : F.Outcome) (o : (L i).Outcome) := v i o.1 ++ u ⟨i,o.1⟩ o.2
    have hh := ih (G := L) (u := l) (z := z) fun i =>
      ih' i (G := fun j => G ⟨i,j⟩) (u := fun j => u ⟨i,j⟩) fun j => k ⟨i,j⟩
    let e : ((F.bind H).bind G).Outcome ≃ (F.bind L).Outcome :=
      Equiv.sigmaAssoc (β := fun i => (H i).Outcome) (fun i j => (G ⟨i,j⟩).Outcome)
    refine (hh.rename (G := (F.bind H).bind G) e ?_).tape ?_
    · rintro ⟨⟨i,j⟩,b⟩
      exact (Matrix.mul_assoc ((G ⟨i,j⟩).K b) ((H i).K j) (F.K i)).symm
    · rintro ⟨⟨i,j⟩,b⟩
      exact (List.append_assoc (t i) (v i j) (u ⟨i,j⟩ b)).symm
  | @rename A B _ _ _ _ _ _ S x F H T y t _ e hk ih =>
    let L (i : F.Outcome) := G (e.symm i)
    have hh := ih (G := L) (u := fun i => u (e.symm i)) (z := z)
      (fun i => by simpa only [e.apply_symm_apply] using k (e.symm i))
    let r : (F.bind L).Outcome ≃ (H.bind G).Outcome :=
      Equiv.sigmaCongrLeft (β := fun i => (G i).Outcome) e.symm
    refine (hh.rename (G := H.bind G) r.symm ?_).tape ?_
    · intro a
      obtain ⟨⟨i,j⟩,rfl⟩ := r.surjective a
      rw [r.symm_apply_apply]
      change (G (e.symm i)).K j * H.K (e.symm i) = (L i).K j * F.K i
      rw [hk,e.apply_symm_apply]
    · intro a
      obtain ⟨⟨i,j⟩,rfl⟩ := r.surjective a
      rw [r.symm_apply_apply]
      change t i ++ u (e.symm i) j = t (e (e.symm i)) ++ u (e.symm i) j
      rw [e.apply_symm_apply]

end Paths

end LinearQFT.Hardware
