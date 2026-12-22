import HexagonV2.Arrange.Endpoints
import HexagonV2.Physical.Restrict
import HexagonV2.Plug.Last

/-!
# The unpaired word and the double words
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Twice HexagonV2.Simulation

theorem leading_layout (g s : ℕ) : Wiring (Plug.split g s) := by
  rintro ⟨i,u⟩
  cases i using Fin.cases with
  | zero =>
    refine ⟨Sum.inl u,fun x => ?_⟩
    change atBit ((Fin.cons x.1 x.2 : Fin (g+1) → Word s) 0) u = atBit x.1 u
    rw [Fin.cons_zero]
  | succ i =>
    refine ⟨Sum.inr (i,u),fun x => ?_⟩
    change atBit ((Fin.cons x.1 x.2 : Fin (g+1) → Word s) i.succ) u = atBit (x.2 i) u
    rw [Fin.cons_succ]

theorem unpaired {η : ℝ} (h : Approx (transform (Fin (g+1)) q) a d η) :
    Approx (fourier (2^q)) (a+64*(g*q)) (d+63) η := by
  have hh := h.change (leading_layout g q)
  rw [Plug.split_transform] at hh
  have he := ((word_hadamards q).copies (Fin g)).adjoint.right (Word q)
  have hc := hh.after he ((adj_iso plus_iso).onRight _)
  rw [qubit_fourier]
  apply (hc.hide (qft_iso _) ?_).mono
  · simp only [ListWord,Fintype.card_fin,width_array,width_word]
    ring_nf; omega
  · omega
  · exact le_rfl
  · rw [zeros_array,zeros_word]
    apply tensor_init _ _ _ plus_iso
    intro x
    rw [wave_sum]; simp [wave]; rfl

theorem flip_size {M N : ℕ} [NeZero M] [NeZero N] (e : M=N) (g : ℕ) :
    let f := Equiv.arrowCongr (Equiv.refl (Fin g)) (ZMod.ringEquivCongr e).toEquiv
    (Overlap.parallel g (fourier N)).submatrix f f = Overlap.parallel g (fourier M) := by
  subst N
  ext i j
  simp [Overlap.parallel]

theorem doubled {η : ℝ} (h : Approx (transform (Fin g) (q*2)) a d η) :
    Approx (Overlap.parallel g (fourier ((2^q)^2))) a d η := by
  rw [← flip_size (pow_mul 2 q 2).symm g,qubit_fourier]
  exact h.change (rows_layout (binary_layout q 2) (Fin g))

end HexagonV2.Arrange
