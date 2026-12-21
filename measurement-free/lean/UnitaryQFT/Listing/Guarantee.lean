import UnitaryQFT.Listing.PlaceControl

/-! Joint and diamond guarantees for the generated lists. In both
cases the data return to the input wires, in their original order. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n a w b m L : ℕ} {ε : ℝ}

theorem Acts.meets {e : Pos A ≃ Fin n} {l : List (Gate (n+w))} {U : Sq A}
    (h : Acts l (config e w) (config e w) U (ε/2)) (hu : IsIso U) (he : 0 ≤ ε) :
    Meets l e U ε := by
  have hj := loadWith_iso e w
  have hd := discard_load e w
  have hw := run_iso l
  have hh := hd.diamond hj hw hu ((operator_error_iff _ _ (by positivity)).mp h)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact ⟨(operator_error_iff _ _ (by positivity)).mp h,
    (Process.TP.single (hw.mul hj)).seq hd.tp,hh⟩

theorem guarantees (s : Layout b n L) {gs : List (Gate (2*b+w))}
    (h : Acts gs (line w) (line w) (qft (2*b)) (tolerance n m)) (hb : bits n m + 4 ≤ b)
    (he : 1/(2:ℝ)^m ≤ ε) :
    let l := emit gs s
    Meets l (plainWires n) (qft n) ε ∧
    Meets (Control.withControl l) (controlledWires n) (ctrl (qft n)) ε := by
  have hε : 0 ≤ ε := (show 0 ≤ 1/(2:ℝ)^m by positivity).trans he
  have hp : Acts (emit gs s) (line (2*b+w)) (line (2*b+w)) (qft n) (ε/2) :=
    Near.mono (emit_correct s (tolerance_pos _ _).le h) (error_budget s hb he)
  have hc := Control.withControl_spec _ (by positivity) hp
  rw [line_eq] at hp
  exact ⟨hp.meets (qft_iso _) hε,Acts.meets hc (ctrl_iso (qft_iso _)) hε⟩

end UnitaryQFT.Preprocessing.Listing
