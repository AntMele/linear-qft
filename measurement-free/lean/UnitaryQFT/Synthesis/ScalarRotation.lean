import UnitaryQFT.Synthesis.Scalar
import UnitaryQFT.Circuit.Controlled
import LinearQFT.Circuit.Modular

/-!
Appendix A. Synthesize rotations using a controlled scalar register.
The auxiliary word may be reused across rotations since we control
the joint error of each call.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Resource Finset
open scoped Matrix.Norms.L2Operator

namespace Scalar

def work (l : ℕ) := 2*l+1+6
def gates (l : ℕ) := 40*(1206*(2*l+1+7))
def clean (l : ℕ) := 2*(2*l+1)+18+1

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {m : ℕ}

/-- A controlled scalar with its control on any specified data wire. -/
theorem wire_block (i : Pos A) {U : Sq (Word m)} {g a : ℕ} (hU : Gates 3 U g a) :
    ∃ V : Sq (A × Word m), Gates 3 V (40*g) (a+1) ∧
      zeroBlock (init A 0) V =
        diagonal (fun x => if atBit x i then U 0 0 else 1) := by
  let B := {j : Pos A // j ≠ i} → Bool
  have he := ((Wiring.single i).prod (Wiring.refl (Word m))).trans
    (Wiring.swapLast Bool B (Word m))
  refine ⟨_, ((ctrl_cost hU).left B).view he, ?_⟩
  ext x y
  rw [read_block, diagonal_apply]
  change onLeft (ctrl U) B (((singleOut i x).1,0),(singleOut i x).2)
      (((singleOut i y).1,0),(singleOut i y).2) = _
  rw [onLeft_apply,ctrl,branches_apply]
  by_cases h : x = y
  · subst y
    cases b : atBit x i <;> simp [b]
  by_cases hr : (singleOut i x).2 = (singleOut i y).2
  · have hc : (singleOut i x).1 ≠ (singleOut i y).1 :=
      fun h' => h ((singleOut i).injective (Prod.ext h' hr))
    rw [if_pos hr, if_neg hc, if_neg h]
  · rw [if_neg hr, if_neg h]

/-- The extra bit of precision accounts for the factor of two in the
squared joint error. The control-zero subspace is untouched. -/
theorem wire_rotation (i : Pos A) {z : ℂ} (hz : ‖z‖ = 1) (l : ℕ) :
    ∃ V : Sq (A × Word (work l)), Gates 3 V (gates l) (clean l) ∧
      Near (V * init A (0 : Word (work l)))
        (init A (0 : Word (work l)) * diagonal (fun x => if atBit x i then z else 1))
        (1 / (2:ℝ)^l) := by
  obtain ⟨U,hU,hu⟩ := scalar_register (2*l+1) hz.le
  obtain ⟨V,hV,hv⟩ := wire_block i hU
  let D := diagonal (fun x => if atBit x i then z else 1)
  have hD : IsIso D := diagonal_iso fun _ => by split <;> simp [hz]
  have h : Near (zeroBlock (init A 0) V) D (1/(2:ℝ)^(2*l+1)) := by
    rw [hv]
    apply diagonal_near (by positivity)
    intro x
    split
    · exact hu
    · rw [sub_self, norm_zero]; positivity
  refine ⟨V,hV,(operator_error_iff _ _ (by positivity)).mpr ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine (joint_sq_le (init_iso _) hV.iso hD).trans ?_
  have h' := (operator_error_iff _ _ (by positivity)).mp h
  refine (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [pow_succ, mul_comm 2 l, pow_mul]
  field_simp
  norm_num

theorem rotation_register {p : ℕ} (t : Word p) (l : ℕ) :
    ∃ V : Sq (Bool × Word (work l)), Gates 3 V (gates l) (clean l) ∧
      Near (V * init Bool (0 : Word (work l)))
        (init Bool (0 : Word (work l)) * rotation t) (1/(2:ℝ)^l) :=
  wire_rotation (A := Bool) () (norm_χ t) l


/-- Compose a list of bit rotations with a single shared work word. -/
theorem wire_product {I : Type} (s : Finset I) (wire : I → Pos A)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) (l : ℕ) :
    ∃ V : Sq (A × Word (work l)), Gates 3 V (s.card * gates l) (clean l) ∧
      Near (V * init A (0 : Word (work l)))
        (init A (0 : Word (work l)) *
          diagonal (fun x => ∏ i ∈ s, if atBit x (wire i) then z i else 1))
        (s.card * (1 / (2:ℝ)^l)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, Gates.skip.mono (Nat.zero_le _) (Nat.zero_le _), ?_⟩
    simpa using near_self (init A (0 : Word (work l)))
  | @insert i s hi ih =>
    obtain ⟨V,hV,hv⟩ := ih
    obtain ⟨W,hW,hw⟩ := wire_rotation (wire i) (hz i) l
    have hu : IsIso (diagonal (fun x : A => ∏ j ∈ s,
        if atBit x (wire j) then z j else 1)) := by
      apply diagonal_iso
      intro x
      rw [norm_prod]
      exact prod_eq_one (fun j _ => by split <;> simp [hz])
    have hm := joint_step hW.iso hu hv hw
    rw [diagonal_mul_diagonal] at hm
    simp only [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, prod_insert hi,
      add_mul, one_mul]
    exact ⟨_,(hW.mul hV).mono (by omega) (by omega),hm⟩

/-- A dyadic clock of arbitrary width. -/
theorem clock_register (t : Word m) (l : ℕ) :
    ∃ V : Sq (Word m × Word (work l)), Gates 3 V (m*gates l) (clean l) ∧
      Near (V * init (Word m) (0 : Word (work l)))
        (init (Word m) (0 : Word (work l)) * clock t) (m * (1/(2:ℝ)^l)) := by
  have he (x : Word m) :
      χ (t*x) = ∏ i : Fin m, if atBit x i then χ (t * 2^i.val) else 1 := by
    simpa only [ZMod.natCast_zmod_val, at_word] using gradient t x
  rw [clock, funext he]
  simpa only [card_univ, Fintype.card_fin] using
    wire_product (A := Word m) univ (fun i : Fin m => i)
      (fun i => χ (t * 2^i.val)) (fun _ => norm_χ _) l

/-- Vector used for kickback. The sign of the shift is negative. -/
def gradientState (m : ℕ) : Ket (Word m) := clock (1 : Word m) *ᵥ plus m

theorem kickback (t : Word m) :
    shift (-t) *ᵥ gradientState m = χ t • gradientState m := by
  funext x
  rw [shift_apply, sub_neg_eq_add, gradientState, Pi.smul_apply, smul_eq_mul, clock_apply, clock_apply,
    one_mul, one_mul, χ_add]
  unfold plus
  ring

theorem prepare_gradient (m l : ℕ) :
    ∃ V : Sq (Word m × Word (work l)), Gates 3 V (m*gates l+m) (clean l) ∧
      len (V *ᵥ basis (0,0) - pairKet (gradientState m) (basis 0)) ≤ m * (1/(2:ℝ)^l) := by
  obtain ⟨H,hH,hh⟩ := plus_cost (P := 3) m
  rw [zeros_word] at hh
  obtain ⟨W,hW,hw⟩ := clock_register (1 : Word m) l
  refine ⟨_, (hW.mul (hH.left _)).mono le_rfl (by omega), ?_⟩
  have h := hw (plus m)
  have he : len (plus m) = 1 := by rw [← hh, hH.iso, len_basis]
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, init, append_product,
    append_product, he, mul_one] at h
  rw [basis_pair, ← mulVec_mulVec, left_product, hh]
  exact h


variable {B : Type} [Fintype B] [DecidableEq B]

omit [Reg A] in
private theorem append_state_near {U : Sq B} {z : B} {v : Ket B} {d : ℝ}
    (h : len (U *ᵥ basis z - v) ≤ d) :
    Near (onRight A U * init A z) (appendKet A v) d := by
  intro x
  rw [sub_mulVec, ← mulVec_mulVec, init, append_product, right_product, append_product]
  have he : pairKet x (U *ᵥ basis z) - pairKet x v = pairKet x (U *ᵥ basis z - v) := by
    funext y
    simp [pairKet, mul_sub]
  rw [he, pair_len, mul_comm]
  exact mul_le_mul_of_nonneg_right h (len_nonneg _)

omit [Reg A] [DecidableEq A] in
private theorem sandwich_near {P W : Sq B} {J K : Op A B} {U : Sq A} {d : ℝ}
    (hP : IsIso P) (hW : IsIso W) (hU : IsIso U) (hp : Near (P*J) K d)
    (hw : W * K = K * U) :
    Near (Pᴴ * W * P * J) (J * U) (2*d) := by
  have hh := post hW hp
  rw [hw] at hh
  have ha := post (adj_iso hP) (chain hh (reverse_near (pre hU hp)))
  rw [← Matrix.mul_assoc Pᴴ (P*J), ← Matrix.mul_assoc Pᴴ P J, hP.gram, Matrix.one_mul] at ha
  rw [two_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  exact ha

omit [Reg A] in
private theorem keep_extra {U : Sq A} {W : Sq (A × Word m)}
    (hw : W * appendKet A (gradientState m) = appendKet A (gradientState m) * U)
    (b : B) :
    let e := (Equiv.prodAssoc A (Word m) B).symm
    let J := appendKet A (pairKet (gradientState m) (basis b))
    (onLeft W B).submatrix e e * J = J * U := by
  dsimp only
  ext ⟨i,x,y⟩ j
  have h := congrArg (fun M => M (i,x) j) hw
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, appendKet, of_apply] at h
  by_cases hy : y = b
  · subst y
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, onLeft_apply, pairKet, appendKet,
      ite_mul, mul_ite] using h
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, onLeft_apply, pairKet, appendKet,
      ite_mul, mul_ite, hy]

/-- Every circuit preserving the ideal gradient on the input subspace can
be run between preparation and inverse preparation. The error bound is
independent of how many times the circuit uses the gradient. -/
theorem reuse_gradient {U : Sq A} {W : Sq (A × Word m)} {g a : ℕ}
    (hU : IsIso U) (hW : Gates 3 W g a)
    (hw : W * appendKet A (gradientState m) = appendKet A (gradientState m) * U) (l : ℕ) :
    ∃ V : Sq (A × (Word m × Word (work l))),
      Gates 3 V (2 * (m*gates l + m) + g) (max (clean l) a) ∧
      Near (V * init A ((0 : Word m), (0 : Word (work l))))
        (init A ((0 : Word m), (0 : Word (work l))) * U)
        (2 * (m * (1/(2:ℝ)^l))) := by
  obtain ⟨P,hP,hp⟩ := prepare_gradient m l
  have hc := (hW.left (Word (work l))).view (Wiring.assoc A (Word m) (Word (work l))).symm
  have h := hP.right A
  refine ⟨_, ((h.adjoint.mul hc).mul h).mono (by omega) (by omega), ?_⟩
  exact sandwich_near h.iso hc.iso hU (append_state_near hp) (keep_extra hw 0)


omit [Reg A] in
/-- Modular subtraction of a function f implements its dyadic phase on
a data register, including arbitrary superpositions. -/
theorem kick_sub (f : A → Word m) :
    move (fun z : A × Word m => (z.1,z.2 - f z.1)) * appendKet A (gradientState m) =
      appendKet A (gradientState m) * diagonal (fun x => χ (f x)) := by
  ext ⟨i,x⟩ j
  rw [mul_diagonal]
  have he (y : Word m) (t : Word m) : x = y - t ↔ y = x + t := by
    rw [eq_sub_iff_add_eq,eq_comm]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, move, appendKet, ite_mul, mul_ite, he]
  by_cases h : i = j
  · subst j
    simp [gradientState, clock_apply, χ_add, plus]
    ring
  · simp [h]

/-- Add a family of selected words with the same gradient register. -/
theorem kick_sum {I : Type} (s : Finset I) (f : I → A → Word m) {g a : ℕ}
    (h : ∀ i, Reversible 3 (fun z : A × Word m => (z.1,z.2 - f i z.1)) g a) :
    ∃ V : Sq (A × Word m), Gates 3 V (s.card * g) a ∧
      V * appendKet A (gradientState m) =
        appendKet A (gradientState m) * diagonal (fun x => χ (∑ i ∈ s, f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,Gates.skip.mono (Nat.zero_le _) (Nat.zero_le _),?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨V,hV,hv⟩ := ih
    refine ⟨_, ((h i).gate.mul hV).mono (by rw [card_insert_of_notMem hi, Nat.succ_mul];omega)
      (by omega),?_⟩
    rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, kick_sub, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    simp only [sum_insert hi, χ_add]

/-- Batches of phase rotations controlled by arbitrary reversible
subtractions. The joint error is independent of the batch size. -/
theorem gradient_batch {I : Type} (s : Finset I) (f : I → A → Word m) {g a : ℕ}
    (h : ∀ i, Reversible 3 (fun z : A × Word m => (z.1,z.2 - f i z.1)) g a) (l : ℕ) :
    ∃ V : Sq (A × (Word m × Word (work l))),
      Gates 3 V (2 * (m*gates l + m) + s.card * g) (max (clean l) a) ∧
      Near (V * init A ((0 : Word m), (0 : Word (work l))))
        (init A ((0 : Word m), (0 : Word (work l))) *
          diagonal (fun x => χ (∑ i ∈ s, f i x)))
        (2 * (m * (1/(2:ℝ)^l))) := by
  obtain ⟨V,hV,hv⟩ := kick_sum s f h
  exact reuse_gradient (diagonal_iso (fun _ => norm_χ _)) hV hv l

/-- A controlled subtraction of an arbitrary constant uses one
projected adder. The same source bit can control many addend bits. -/
theorem sub_wire (i : Pos A) (t : Word m) :
    Reversible 3 (fun z : A × Word m => (z.1,z.2 - if atBit z.1 i then t else 0))
      (45*m+1) (m+1) := by
  let f (x : A) := if atBit x i then t else 0
  have hf : Projection f := by
    intro j
    cases hb : atBit t j
    · left
      refine ⟨false, ?_⟩
      intro x
      cases h : atBit x i <;> simp [f,h,hb,at_word]
    · right
      refine ⟨i, ?_⟩
      intro x
      cases h : atBit x i <;> simp [f,h,hb,at_word]
  exact (projected_add (P := 3) le_rfl hf).inverse (fun z => by simp [f])


private theorem sub_two (t : Word m) :
    Reversible 3 (fun z : (Bool × Bool) × Word m =>
      (z.1,z.2 - if z.1.1 && z.1.2 then t else 0)) (40*(45*m+1)) (m+2) := by
  apply ((ctrl_cost (sub_wire (A := Bool) () t).gate).view (Wiring.assoc _ _ _)).congr
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  cases a <;> cases c <;> simp [ctrl, branches_apply, Matrix.one_apply, move]

/-- A doubly controlled subtraction includes the case of coincident wires. -/
theorem sub_pair (i j : Pos A) (t : Word m) :
    Reversible 3 (fun z : A × Word m =>
      (z.1,z.2 - if atBit z.1 i && atBit z.1 j then t else 0))
      (40*(45*m+1)) (m+2) := by
  by_cases h : j = i
  · subst j
    simpa using (sub_wire i t).mono
      (by omega : 45*m+1 ≤ 40*(45*m+1)) (by omega : m+1 ≤ m+2)
  have he := ((Wiring.pair i j h).prod (Wiring.refl (Word m))).trans
    (Wiring.swapLast (Bool × Bool) _ (Word m))
  apply (((sub_two t).left _).view he).change
  rintro ⟨x,y⟩
  change ((splitPair i j h).symm ((splitPair i j h x).1, (splitPair i j h x).2),
    y - if atBit x i && atBit x j then t else 0) = _
  rw [Prod.mk.eta, Equiv.symm_apply_apply]

/-- One preparation for an entire list of one- and two-wire phases.
Repeating a wire in a pair specifies an ordinary one-wire phase. -/
theorem phase_batch {I : Type} (s : Finset I) (i j : I → Pos A) (t : I → Word m) (l : ℕ) :
    ∃ V : Sq (A × (Word m × Word (work l))),
      Gates 3 V (2 * (m*gates l + m) + s.card * (40*(45*m+1))) (max (clean l) (m+2)) ∧
      Near (V * init A ((0 : Word m), (0 : Word (work l))))
        (init A ((0 : Word m), (0 : Word (work l))) *
          diagonal (fun x => ∏ k ∈ s,
            if atBit x (i k) && atBit x (j k) then χ (t k) else 1))
        (2 * (m * (1/(2:ℝ)^l))) := by
  have he := gradient_batch s (fun k (x : A) =>
      if atBit x (i k) && atBit x (j k) then t k else 0)
    (fun k => sub_pair (i k) (j k) (t k)) l
  simpa only [χ_sum, apply_ite χ, χ_zero] using he

end Scalar
end UnitaryQFT
