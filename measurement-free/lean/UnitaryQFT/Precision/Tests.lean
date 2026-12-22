import UnitaryQFT.Precision.Fourier
import UnitaryQFT.Precision.Transport
import LinearQFT.Quantum.Standard

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! The ordinary and controlled transforms pass the same two tests.
The first forces a mark on every data wire. The second detects the
precision by looking at the least significant output bit. -/

open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {n g : ℕ} {V : Sq A} {W : Sq (A × B)} {z : B} {ε : ℝ}

structure Tests (n : ℕ) (V : Sq A) where
  iso : IsIso V
  data : Fin n ↪ Pos A
  zero : A
  clear : ∀ i, atBit zero (data i) = false
  half : ∀ (i : Fin n) (ψ : Ket A), (∀ y, atBit y (data i) = true → ψ y = 0) →
    2 * ‖star (V *ᵥ basis zero) ⬝ᵥ ψ‖^2 ≤ len ψ^2
  probe : Probe A
  input : A
  pass : probe.op *ᵥ (V *ᵥ basis input) = V *ᵥ basis input

def ordinary (h : 4 ≤ n) : Tests n (qft n) where
  iso := qft_iso _
  data := Function.Embedding.refl (Fin n)
  zero := 0
  clear _ := bit_zero _
  half i ψ hψ := by
    rw [qft_zero]
    exact Locality.overlap_half i hψ
  probe := low h
  input := scaled n 4 1
  pass := qft_pass h

def controlled (h : 4 ≤ n) : Tests n (ctrl (qft n)) where
  iso := ctrl_iso (qft_iso _)
  data := Function.Embedding.inr
  zero := (true,0)
  clear _ := bit_zero _
  half i ψ hψ := controlled_overlap_half i ψ fun x => hψ (true,x)
  probe := controlledLow h
  input := (true,scaled n 4 1)
  pass := controlled_pass h

namespace Tests

variable (T : Tests n V)
include T

omit [Reg B] in
theorem output (hw : IsIso W) (hd : Process.diamond (reduced W z) (Process.single V) ≤ ε)
    (x : A) : TraceLE ((readRight A B).act (pureState ((W * init A z) *ᵥ basis x)) -
      pureState (V *ᵥ basis x)) ε := by
  have ht : (reduced W z).TP :=
    (Process.TP.single (hw.mul (init_iso z))).seq readRight_tp
  have he := (Process.diamond_le ht (Process.TP.single T.iso) _).mp hd
  have h := he.noRef (TraceLE.normalized (len_basis x))
  rw [reduced,Process.seq_act,Process.single_act,Process.single_act,pure_evolve,pure_evolve] at h
  exact h

theorem marked (hw : IsIso W) (hd : Process.diamond (reduced W z) (Process.single V) < 1)
    {S : Finset (Pos (A × B))} (hS : Changes W S) : n ≤ S.card := by
  let e : Fin n → Pos (A × B) := fun i => Sum.inl (T.data i)
  have he : Function.Injective e := Sum.inl_injective.comp T.data.injective
  have hc : univ.image e ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    by_contra hi
    have hu := (T.iso (basis T.zero)).trans (len_basis _)
    have ht : (reduced W z).TP :=
      (Process.TP.single (hw.mul (init_iso z))).seq readRight_tp
    have h := ((Process.diamond_le ht (Process.TP.single T.iso) _).mp le_rfl).noRef
      (TraceLE.normalized (len_basis T.zero))
    rw [Process.single_act,pure_evolve] at h
    refine (not_le_of_gt hd) (error_of_low_overlap _ hu (basis T.zero) ?_ h)
    rintro ⟨_,r⟩
    apply T.half i
    intro y hy
    rw [mul_basis]
    change ((readRight A B).K r * (W * init A z)) y T.zero = 0
    rw [readRight_mul,mul_init]
    by_contra hn
    have hh : atBit y (T.data i) = atBit T.zero (T.data i) := hS _ _ hn (e i) hi
    rw [hy,T.clear] at hh
    contradiction
  simpa only [card_image_of_injective _ he,card_univ,Fintype.card_fin] using card_le_card hc

/-- Apply the list bound and use the first test to count the data wires. -/
theorem gap (hw : Discrete W g) (hd : Process.diamond (reduced W z) (Process.single V) < 1) :
    n ≤ g ∧ (2:ℝ)^n ≤ 2^(g+6) *
      loss (onLeft T.probe.op B) ((W * init A z) *ᵥ basis T.input) := by
  obtain ⟨S,hS,hg,h⟩ := circuit_gap hw (T.probe.left B) (T.input,z)
  have hm := T.marked hw.iso hd hS
  have he : (W * init A z) *ᵥ basis T.input = W *ᵥ basis (T.input,z) := by
    funext y; rcases y with ⟨y,r⟩; simp only [mul_basis,mul_init]
  rw [Probe.left_op] at h
  rw [he]
  exact ⟨hm.trans hg,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans h⟩

omit [Reg B] in
theorem pass_joint (z : B) :
    onLeft T.probe.op B *ᵥ ((init A z * V) *ᵥ basis T.input) =
      (init A z * V) *ᵥ basis T.input := by
  funext y; rcases y with ⟨y,r⟩
  rw [onLeft_mulVec]
  by_cases hr : r = z
  · subst r
    simp only [mul_basis,init_mul,if_true]
    simpa only [mul_basis] using congrFun T.pass y
  · simp [init_mul,hr,mulVec,dotProduct]

theorem diamond_raw (hw : Discrete W g) (hε : ε < 1)
    (hd : Process.diamond (reduced W z) (Process.single V) ≤ ε) :
    n ≤ g ∧ (2:ℝ)^n ≤ 2^(g+5) * ε := by
  obtain ⟨hn,hh⟩ := T.gap hw (hd.trans_lt hε)
  have hu := (T.iso (basis T.input)).trans (len_basis _)
  have hc := loss_diamond T.probe.iso T.pass hu (T.output hw.iso hd T.input)
  refine ⟨hn,hh.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_)⟩
  rw [pow_succ]; ring

theorem joint_raw (hw : Discrete W g) (hε : 0 < ε) (he : ε < 1)
    (hj : ‖W * init A z - init A z * V‖ ≤ ε/2) :
    n ≤ g ∧ (2:ℝ)^n ≤ 2^(g+4) * ε^2 := by
  have h := (operator_error_iff _ _ (by positivity : 0 ≤ ε/2)).mpr hj
  have hd := joint_diamond hw.iso T.iso (by positivity) h
  obtain ⟨hn,hh⟩ := T.gap hw (hd.trans_lt (by linarith))
  have hu := ((hw.iso.mul (init_iso z)) (basis T.input)).trans (len_basis _)
  have hk := h.apply (basis T.input)
  rw [len_basis,mul_one] at hk
  have hc := (loss_joint (T.probe.iso.onLeft B) hu (T.pass_joint z)).trans
    (pow_le_pow_left₀ (len_nonneg _) hk 2)
  refine ⟨hn,hh.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_)⟩
  rw [pow_succ,pow_succ]; ring

end Tests

end UnitaryQFT.Precision
