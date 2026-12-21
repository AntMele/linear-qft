import UnitaryQFT.Synthesis.Direct
import UnitaryQFT.Synthesis.ScalarRotation

/-! A quadratic product-phase circuit, independent of the sparse
cyclic construction. It uses s controlled subtractions, one per bit
of the first input, all on the same s-bit phase-gradient register. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix LinearQFT LinearQFT.Circuit Shifts Twirl
open scoped Matrix.Norms.L2Operator

variable {s : ℕ}

private def row (i : Fin s) (x : Shift s) : Word s :=
  if bit x.1 i then 2^i.val * x.2 else 0

private theorem rows (x : Shift s) : ∑ i, row i x = x.1*x.2 := by
  conv_rhs => rw [← word_expansion x.1,Finset.sum_mul]
  simp [row,ite_mul]

private theorem controlled_row (i : Fin s) :
    Reversible 3 (fun z : Bool × (Word s × Word s) =>
      (z.1,z.2.1,z.2.2 - if z.1 then 2^i.val * z.2.1 else 0))
      (40*(45*s+1)) (s+2) := by
  have hp : Projection (fun x : Word s => 2^i.val * x) := by
    simpa only [scaled,Nat.sub_sub_self i.isLt.le,ZMod.natCast_zmod_val] using
      Projection.scaledWord s s (s-i.val)
  have hs : Reversible 3 (fun z : Word s × Word s => (z.1,z.2 - 2^i.val * z.1))
      (45*s+1) (s+1) := (projected_add le_rfl hp).inverse (fun z => by simp)
  apply (ctrl_cost hs.gate).congr
  ext ⟨a,x,y⟩ ⟨b,t,u⟩
  cases a <;> cases b <;> simp [ctrl,branches_apply,Matrix.one_apply,move]

private theorem subtract_row (i : Fin s) :
    Reversible 3 (fun z : Shift s × Word s => (z.1,z.2 - row i z.1))
      (40*(45*s+1)) (s+2) := by
  have he := ((Wiring.assoc (Word s) (Word s) (Word s)).trans
    ((Wiring.single (A := Word s) i).prod (Wiring.refl _))).trans (Wiring.swapLast _ _ _)
  apply (((controlled_row i).left _).view he).change
  rintro ⟨⟨x,y⟩,z⟩
  let k := singleOut (A := Word s) i
  change (((k.symm ((k x).1,(k x).2)),y),z - row i (x,y)) = _
  rw [Prod.mk.eta,Equiv.symm_apply_apply]

private theorem error (s : ℕ) :
    2 * (s * (1/(2:ℝ)^(2*s+2))) ≤ 1 / (2:ℝ)^s := by
  have hh : (s:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  rw [pow_add,mul_comm 2 s,pow_mul]
  field_simp
  nlinarith

private theorem rewire {A B D : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    {V : Sq (A × B)} {U : Sq A} {δ : ℝ} {a : B} {d : D}
    (e : D ≃ B) (he : e d = a) (h : Near (V * init A a) (init A a * U) δ) :
    let E := (Equiv.refl A).prodCongr e
    Near (V.submatrix E E * init A d) (init A d * U) δ := by
  subst a
  dsimp only
  convert h.coords ((Equiv.refl A).prodCongr e) (Equiv.refl A) using 1
  · ext ⟨i,x⟩ j
    simp [mul_init]
  · ext ⟨i,x⟩ j
    simp [init_mul]

theorem schoolbook_space (hs : 1 ≤ s) :
    ∃ w ≤ 40*s, ∃ U : Sq (Shift s × Word w),
      Alphabet U ((15000000*s)*s) (40*s) ∧
      let J := init (Shift s) (0 : Word w)
      ‖U * J - J * phasePair (full s)‖ ≤ 1 / (2:ℝ)^s := by
  let l := 2*s+2
  obtain ⟨V,hV,h⟩ := Scalar.gradient_batch univ row subtract_row l
  have hd : diagonal (fun x : Shift s => χ (∑ i, row i x)) = phasePair (full s) := by
    unfold phasePair
    congr 1
    funext x
    rw [rows,Twirl.full_phase]
  rw [hd] at h
  obtain ⟨e,he,hz⟩ := word_wiring (Word s × Word (Scalar.work l))
  rw [zeros_prod,zeros_word,zeros_word] at hz
  have hg := Alphabet.of_gates (hV.view ((Wiring.refl (Shift s)).prod he))
  refine ⟨_,?_,_,hg.mono ?_ ?_,(operator_error_iff _ _ (by positivity)).mp
    (rewire e hz (h.mono (error s)))⟩
  · rw [width_prod,width_word,width_word]
    unfold Scalar.work l
    omega
  · rw [card_univ,Fintype.card_fin]
    unfold Scalar.gates l
    nlinarith only [Nat.le_mul_of_pos_left s hs]
  · unfold Scalar.clean l
    omega

theorem schoolbook (hs : 1 ≤ s) :
    ∃ w ≤ (15000000*s)*s, ∃ U : Sq (Shift s × Word w),
      Alphabet U ((15000000*s)*s) ((15000000*s)*s) ∧
      let J := init (Shift s) (0 : Word w)
      ‖U * J - J * phasePair (full s)‖ ≤ 1 / (2:ℝ)^s := by
  obtain ⟨w,hw,U,hU,he⟩ := schoolbook_space hs
  have h : 40*s ≤ (15000000*s)*s := by nlinarith
  exact ⟨w,hw.trans h,U,hU.mono le_rfl h,he⟩

end UnitaryQFT.Product
