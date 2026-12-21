import UnitaryQFT.Synthesis.TruncatedCircuit

/-! Linear-size synthesis for a fixed number of diagonals. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Subword Scalar

variable {p w : ℕ}

def charge (w : ℕ) := w * (40*(45*w+1)) + (w+2) + 1

theorem stage_cost (w p : ℕ) : WithGradient w (stage w p) (charge w - 1) := by
  let A := Bool × Bits p
  let f (i : ℕ) (x : A) :=
    if x.1 && low x.2 i then scaled w (p+1-i) 1 else 0
  have hc (i : ℕ) : Reversible 3 (fun z : A × Word w => (z.1,z.2 - f i z.1))
      (40*(45*w+1)) (w+2) := by
    by_cases h : i < p
    · simpa only [f,low,dif_pos h] using
        (sub_pair (A := A) (Sum.inl ()) (Sum.inr (⟨i,h⟩,())) (scaled w (p+1-i) 1))
    · apply (Reversible.skip.mono (Nat.zero_le _) (Nat.zero_le _)).change
      intro z
      simp [f,low,h]
  obtain ⟨V,hV,hv⟩ := kick_sum (Ico (p+1-w) p) f hc
  have hl : (Ico (p+1-w) p).card ≤ w := by rw [Nat.card_Ico]; omega
  have h := Nat.mul_le_mul_right (40*(45*w+1)) hl
  refine ⟨V,hV.mono (by unfold charge; omega) (by unfold charge; omega),?_⟩
  rw [hv,stage]
  congr 2
  funext x
  cases hx : x.1 <;> simp [f,hx,band]

theorem forward_cost (w p : ℕ) : WithGradient w (forward w p) (p*charge w) := by
  induction p with
  | zero =>
    have h : forward w 0 = 1 := by
      ext x y
      rw [Subsingleton.elim x y, one_apply_eq]
      simp [forward]
    rw [h,zero_mul]
    exact WithGradient.plain Gates.skip le_rfl w
  | succ p ih =>
    have hh := WithGradient.plain ((Gates.H (P := 3)).left (Bits p)) (by decide) w
    have hc := (((ih.right Bool).mul (stage_cost w p)).mul hh)
    rw [← one_step] at hc
    have hv := hc.view (split_wire p).symm
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hv
    exact hv.mono (by rw [Nat.succ_mul]; unfold charge; omega)

theorem forward_iso (p : ℕ) (hw : 0 < w) : IsIso (forward w p) := by
  have h := (isIso_gram _ (truncated_gram p hw)).coords (reversed p).symm (bitsEquiv p).symm
  rw [truncated_eq p hw,submatrix_submatrix,Equiv.self_comp_symm,Equiv.self_comp_symm,
    submatrix_id_id] at h
  exact h

end UnitaryQFT.Readout
