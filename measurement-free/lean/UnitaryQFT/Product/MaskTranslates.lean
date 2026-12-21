import UnitaryQFT.Product.MaskTranscript

/-! Mask words act by translations on the data. The inverse reads
the mask bits first and subtracts the translation from the data. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Seed
open scoped Real Classical

variable {k C m : ℕ} {R : Type}

def decodePlanes (r : Planes R m) : Grid (2^m) R :=
  fun i => (bitsEquiv m).symm (fun j => r j i)

@[simp] theorem planes_decode (r : Planes R m) : planes (decodePlanes r) = r := by
  funext j i
  exact congrFun ((bitsEquiv m).apply_symm_apply (fun j => r j i)) j

@[simp] theorem decode_planes (x : Grid (2^m) R) : decodePlanes (planes x) = x := by
  funext i
  exact (bitsEquiv m).symm_apply_apply (x i)

variable (B : Planes R m → Grid (2^m) (Fin k))

def maskEquiv : (Grid (2^m) (Fin k) × Planes R m) ≃ Planes (Fin k ⊕ R) m where
  toFun z j := Sum.elim (planes (z.1 + B z.2) j) (z.2 j)
  invFun v := (decodePlanes (left v) - B (right v), right v)
  left_inv := by
    rintro ⟨x,r⟩
    change (decodePlanes (planes (x + B r)) - B r,r) = _
    rw [decode_planes,add_sub_cancel_right]
  right_inv := by
    intro v
    simp only [sub_add_cancel,planes_decode]
    funext j i
    cases i <;> rfl

variable [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)

theorem accepted_eq (L : ℝ) (x : Grid (2^m) (Fin k)) (s : Planes R m) :
    F.accepted a (maskEquiv B) L x s =
    if s ∈ transcripts F m L then
      (∑ r, data F a s (x+B r) * amplitude (right a) (right (F.guess s)) r) /
        Fintype.card (Planes R m) else 0 := by
  simp only [transcripts,mem_filter,mem_univ,true_and,Seed.Family.accepted]
  split
  · congr 1
    exact sum_congr rfl fun r _ => amplitude_split a (F.guess s) (x+B r) r
  · rfl

end UnitaryQFT.Product.Mask
