import UnitaryQFT.Product.BandAngle
import UnitaryQFT.Product.ModularSeed
import UnitaryQFT.Synthesis.ScalarRotation
import UnitaryQFT.Synthesis.Approx

/-! A single gradient register implements all retained diagonals.
The approximation error only comes from preparing and returning that register. -/
noncomputable section
namespace UnitaryQFT.Product.Band
open LinearQFT LinearQFT.Circuit Finset Matrix Cyclic.Modular
open scoped Matrix.Norms.L2Operator
variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def diagonals (w m : ℕ) (I : Type) [Fintype I] :=
  univ.filter (fun t : I × Fin m × Fin m =>
    m-w ≤ t.2.1.val+t.2.2.val ∧ t.2.1.val+t.2.2.val < m)

omit [DecidableEq I] in
theorem count (w m : ℕ) (I : Type) [Fintype I] :
    (diagonals w m I).card ≤ Fintype.card I * m * w := by
  let f (t : I × Fin m × Fin m) := (t.1,t.2.1,m-1-(t.2.1.val+t.2.2.val))
  have h : (diagonals w m I).card ≤
      ((univ : Finset I) ×ˢ ((univ : Finset (Fin m)) ×ˢ range w)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨i,j,l⟩ h
      simp only [diagonals,mem_coe,mem_filter] at h
      simp [f]
      omega
    · rintro ⟨i,j,l⟩ h ⟨i',j',l'⟩ h' e
      simp [diagonals,f] at h h' e
      obtain ⟨rfl,rfl,he⟩ := e
      have : l = l' := Fin.ext (by omega)
      rw [this]
  simpa [Nat.mul_assoc] using h

private theorem factor (w m r : ℕ) :
    (if m-w ≤ r ∧ r < m then χ (scaled w (m-r) 1) else 1) =
      χ ((2 : Word m)^r) * (if r < m-w then turn (-((2:ℝ)^r / 2^m)) else 1) := by
  by_cases hr : r < m
  · have hc : χ ((2 : Word m)^r) = turn ((2:ℝ)^r / 2^m) := by
      simpa using χ_nat m (2^r)
    by_cases hw : r < m-w
    · rw [if_neg (by omega),if_pos hw,hc,← turn_add]
      simp
    rw [if_pos (by omega),if_neg hw,mul_one,hc,χ_scaled (by omega),χ_nat]
    rw [show (2:ℝ)^m = 2^r * 2^(m-r) by rw [← pow_add]; congr 1; omega]
    congr 1
    push_cast
    field_simp
  have he : (2 : Word m)^m = 0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)
  rw [if_neg (by omega),if_neg (by omega), show (2:Word m)^r = 0 by
    rw [show r = m+(r-m) by omega,pow_add,he,zero_mul]]
  simp

private def xwire (t : I × Fin m × Fin m) : Pos (W m I × W m I) := .inl (t.1,t.2.1)
private def ywire (t : I × Fin m × Fin m) : Pos (W m I × W m I) := .inr (t.1,t.2.2)
private def pitch (w : ℕ) (t : I × Fin m × Fin m) :=
  scaled w (m-(t.2.1.val+t.2.2.val)) 1

theorem phases (w : ℕ) (z : W m I × W m I) :
    (∏ t ∈ diagonals w m I, if atBit z (xwire t) && atBit z (ywire t) then
      χ (pitch w t) else 1) =
      wave z.1 z.2 * ∏ j : Fin m, ∏ i, if bit (z.1 i) j then phase (-(2*angle w z.2 j i)) else 1 := by
  rw [diagonals,prod_filter,Fintype.prod_prod_type,Transfer.wave_prod,
    prod_comm (f := fun (j : Fin m) (i : I) => if bit (z.1 i) j then
      phase (-(2*angle w z.2 j i)) else 1),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : ZMod.stdAddChar (z.1 i * z.2 i) = ∏ j : Fin m, ∏ l : Fin m,
      if bit (z.1 i) j ∧ bit (z.2 i) l then χ ((2 : Word m)^(j.val+l.val)) else 1 := by
    change χ _ = _
    conv_lhs => rw [← word_expansion (z.1 i),← word_expansion (z.2 i),sum_mul,χ_sum]
    refine prod_congr rfl fun j _ => ?_
    rw [mul_sum,χ_sum]
    refine prod_congr rfl fun l _ => ?_
    cases bit (z.1 i) j <;> cases bit (z.2 i) l <;> simp [pow_add]
  rw [Fintype.prod_prod_type,h,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [omitted,← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  change (if m-w ≤ j.val+l.val ∧ j.val+l.val < m then
    (if bit (z.1 i) j && bit (z.2 i) l then χ (scaled w (m-(j.val+l.val)) 1) else 1)
    else 1) = _
  cases bit (z.1 i) j <;> cases bit (z.2 i) l <;> simp
  simpa using factor w m (j.val+l.val)

def cost (w d m r : ℕ) := 3000000*(w+1)^2 * (d+m*r+1)

private theorem small (w d : ℕ) :
    2 * (w * (1/(2:ℝ)^(d+w+1))) ≤ 1/(2:ℝ)^d := by
  rw [pow_succ,pow_add]
  have hw : (w:ℝ) ≤ 2^w := by exact_mod_cast (Nat.lt_two_pow_self (n:=w)).le
  field_simp
  linarith

private theorem entry {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {U V : Op A B} {d : ℝ} (h : Near U V d) (x : B) (y : A) :
    ‖U x y - V x y‖ ≤ d := by
  let v := (U - V) *ᵥ basis y
  have he : ‖v x‖ ≤ len v := by
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hv := h (basis y)
  rw [len_basis, mul_one] at hv
  simpa only [v,mul_basis,Matrix.sub_apply] using he.trans hv

theorem compile (w d : ℕ) (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) :
    ∃ U : Sq (W m I × W m I), Compiles U (cost w d m (Fintype.card I)) ∧
      ∀ z, ‖U z z - wave z.1 z.2 * (∏ j : Fin m, ∏ i, if bit (z.1 i) j then
        phase (-(2*angle w z.2 j i)) else 1)‖ ≤ 1/(2:ℝ)^d := by
  let A := W m I × W m I
  let l := d+w+1
  let B := Word w × Word (Scalar.work l)
  obtain ⟨V,hV,h⟩ := Scalar.phase_batch (A:=A) (diagonals w m I) xwire ywire (pitch w) l
  let U : Sq A := fun x y => V (x,zeros B) (y,zeros B)
  refine ⟨U, Compiles.of_aux hV ?_ ?_ ?_ (fun _ _ => rfl),?_⟩
  · rw [width_prod,width_word,width_word]
    unfold Scalar.work cost l
    ring_nf
    omega
  · refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count w m I)) _).trans ?_
    unfold Scalar.gates cost l
    ring_nf
    omega
  · unfold Scalar.clean cost l
    apply max_le <;> ring_nf <;> omega
  · intro z
    rw [← phases]
    have hi := entry h (z,((0 : Word w), (0 : Word (Scalar.work l)))) z
    simp only [mul_init,init_mul,↓reduceIte,diagonal_apply_eq] at hi
    simpa only [U,B,zeros_prod,zeros_word] using hi.trans (small w d)

end UnitaryQFT.Product.Band
