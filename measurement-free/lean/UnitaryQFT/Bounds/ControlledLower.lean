import UnitaryQFT.Bounds.Lower
import UnitaryQFT.Quantum.Control

/-! A lower bound for controlled QFTs with arbitrary work registers.
We set the control to one and test the output on zero data. -/

noncomputable section
namespace UnitaryQFT
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler

/-- Only the part with control one contributes to the target overlap.
The part with control zero can only increase the squared length. -/
theorem controlled_overlap_half {n : ℕ} (i : Fin n) (y : Ket (Bool × Word n))
    (hy : ∀ x : Word n, bit x i = true → y (true,x) = 0) :
    2 * ‖star (ctrl (qft n) *ᵥ basis (true,0)) ⬝ᵥ y‖^2 ≤ len y ^ 2 := by
  have he : star (ctrl (qft n) *ᵥ basis (true,0)) ⬝ᵥ y =
      star (plus n) ⬝ᵥ (fun x => y (true,x)) := by
    rw [← qft_zero]
    simp [dotProduct, Fintype.sum_prod_type, mul_basis, ctrl, branches_apply]
  rw [he]
  refine (Locality.overlap_half (y := fun x => y (true,x)) i hy).trans ?_
  simp only [len_sq, Fintype.sum_prod_type, Fintype.sum_bool]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- For diamond error less than one, at least n gates from H, T and CNOT
are necessary even if all the work registers may be discarded. -/
theorem controlled_gate_lower {B : Type} [Reg B] [Fintype B] [DecidableEq B]
    {n g : ℕ} {W : Sq ((Bool × Word n) × B)} {z : B}
    (h : Discrete W g)
    (he : Process.diamond (reduced W z) (Process.single (ctrl (qft n))) < 1) :
    n ≤ g := by
  by_contra! hsmall
  obtain ⟨S,hs,hS⟩ := gate_support h
  let data : Fin n → (Pos Bool ⊕ Fin n) ⊕ Pos B := fun i => .inl (.inr i)
  have hc : ¬ ∀ i : Fin n, data i ∈ S := by
    intro hall
    have hc : univ.image data ⊆ S := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hall j
    have hh := card_le_card hc
    have hinj : Function.Injective data := Sum.inl_injective.comp Sum.inr_injective
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hh
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have ht : (reduced W z).TP :=
    (Process.TP.single (h.iso.mul (init_iso z))).seq readRight_tp
  have hu := ctrl_iso (qft_iso n)
  have hD := (Process.diamond_le ht (Process.TP.single hu) _).mp le_rfl
  have hx : TraceLE (pureState (basis (true, (0 : Word n)))) 1 := by
    simpa using TraceLE.pure (basis (true, (0 : Word n)))
  have hd := hD.noRef hx
  rw [Process.single_act, pure_evolve] at hd
  have hn := (hu (basis (true,0))).trans (len_basis _)
  refine (not_le_of_gt he) (error_of_low_overlap _ hn (basis (true,0)) ?_ hd)
  rintro ⟨_,r⟩
  apply controlled_overlap_half i
  intro x hx'
  rw [mul_basis]
  change ((readRight (Bool × Word n) B).K r * (W * init (Bool × Word n) z))
    (true,x) (true,0) = 0
  rw [readRight_mul, mul_init]
  by_contra hne
  have hh : bit x i = bit (0 : Word n) i := hS _ _ hne (data i) hi
  simp [hx'] at hh

end UnitaryQFT
