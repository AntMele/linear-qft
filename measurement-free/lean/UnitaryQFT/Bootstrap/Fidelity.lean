import UnitaryQFT.Bootstrap.Trace
import UnitaryQFT.Calibration.Program

/-! The simulated overlap is the normalized trace against the transform with all work wires returned to zero. A bound on its real part controls even a worst-case input. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {s w : ℕ} {d : ℝ} {gs : List (Gate (s+w))}

noncomputable def fidelity (gs : List (Gate (s+w))) :=
  (Twirl.overlap (Fourier.core (s:=s) (w:=w) (a:=0) gs)).re

theorem input_wire (w : ℕ) (x : Word s) :
    Fourier.input w 0 x = line w x := by
  funext j
  change Fin (s+w) at j
  have he : (@finSumFinEquiv (s+w) 0).symm j = (Sum.inl j : Fin (s+w) ⊕ Fin 0) :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j : Fin (s+w) ⊕ Fin 0)
  unfold Fourier.input
  rw [he]
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i => simp [line,bit]
  | inr i => simp [line]

theorem compression (gs : List (Gate (s+w))) :
    (move (line (n:=s) w))ᴴ * (run gs * move (line (n:=s) w)) =
       Fourier.core (s:=s) (w:=w) (a:=0) gs := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fourier.core,of_apply,input_wire,input_wire]
  simp only [move_col]
  simp only [conjTranspose_apply,move,of_apply,apply_ite,star_one,star_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem total (gs : List (Gate (s+w))) :
    let E := run gs * move (line (n:=s) w) - move (line w) * qft s
    (Eᴴ * E).trace.re = 2*2^s*(1-fidelity gs) := by
  intro E
  have hi := line_iso s w
  unfold E
  rw [trace_identity ((run_iso _).mul hi) (hi.mul (qft_iso _)),conjTranspose_mul,
    Matrix.mul_assoc,compression,fidelity,Twirl.overlap,show (2:ℂ)^s = ↑((2:ℝ)^s) by push_cast;rfl,
    Complex.div_ofReal_re]
  simp only [ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem deficit (h : Acts gs (line w) (line w) (qft s) d) :
    2*(1-fidelity gs) ≤ d^2 := by
  have he := trace_bound h
  rw [total] at he
  simp only [ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^s)
  linarith

theorem joint (hd : 0 ≤ d) (h : 2*2^s*(1-fidelity gs) ≤ d^2) :
    Acts gs (line w) (line w) (qft s) d := by
  apply of_trace hd
  rw [total]
  exact h

end UnitaryQFT.Preprocessing.Bootstrap
