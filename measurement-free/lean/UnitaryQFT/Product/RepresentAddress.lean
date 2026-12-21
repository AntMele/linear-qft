import UnitaryQFT.Product.RepresentUniform

/-! The two addresses of Appendix G.3. The second call compensates for
the shift introduced in the check words of the first call. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Cyclic.Modular
variable {I R J : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Reg J] {m g b h : ℕ}

local notation "G" => W m I
local notation "P" => W m R
local notation "T" => (G × G × G) × P

def outer (C : Matrix R I ℤ) (z : T) : W m (I ⊕ R) × W m (I ⊕ R) :=
  (Sum.elim (z.1.1 + applyWords Cᵀ z.2) z.2,
    Sum.elim z.1.2.1 (-applyWords C (z.1.2.1 + z.1.2.2)))

def inner (C : Matrix R I ℤ) (z : T) : G × G :=
  (z.1.2.2,applyWords Cᵀ z.2)

omit [DecidableEq I] [DecidableEq R] in
theorem cancellation (C : Matrix R I ℤ) (x y z : G) (r : P) :
    let a := outer C ((x,y,z),r)
    let d := inner C ((x,y,z),r)
    wave a.1 a.2 * wave d.1 d.2 = wave x y := by
  simp only [wave,outer,inner,← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,Pi.neg_apply,applyWords,add_mul,mul_add,mul_neg,sum_neg_distrib,
    sum_add_distrib,Finset.mul_sum,Finset.sum_mul,transpose_apply]
  rw [sum_comm (s:=(univ : Finset R)) (t:=(univ : Finset I)),sum_comm (s:=(univ : Finset R)) (t:=(univ : Finset I))]
  simp only [mul_left_comm,mul_comm]
  abel

theorem address_pair {C : Matrix R I ℤ} (hc : Batch.Both C b) :
    Eval m (outer (m:=m) C) (2*b+2*Fintype.card I+Fintype.card R+1) ∧
    Eval m (inner (m:=m) C) b := by
  have hx : Projection (fun z : T => z.1.1) := Projection.fst.comp Projection.fst
  have hy : Projection (fun z : T => z.1.2.1) :=
    Projection.fst.comp (Projection.snd.comp Projection.fst)
  have hz : Projection (fun z : T => z.1.2.2) :=
    Projection.snd.comp (Projection.snd.comp Projection.fst)
  have hr : Projection (fun z : T => z.2) := Projection.snd
  have ht := (Eval.proj hr).apply hc.2
  have hl := (((Eval.proj hx).add ht).pair (Eval.proj hr)).map join_proj
  have hw := ((((Eval.proj hy).add (Eval.proj hz)).apply hc.1).neg)
  have hs := ((Eval.proj hy).pair hw).map join_proj
  constructor
  · convert hl.pair hs using 1
    omega
  · simpa only [zero_add] using (Eval.proj hz).pair ht

/-- A variant for an independent output transcript. When the mask
itself is the transcript workspace, use mask_diagonal instead. -/
theorem mask_circuit {C : Matrix R I ℤ} (hc : Batch.Both C b)
    {U : Sq ((W m (I ⊕ R) × W m (I ⊕ R)) × J)} {V : Sq (G × G)}
    (hu : Compiles U g) (hv : Compiles V h) :
    ∃ Z : Sq ((G × G × G) × J), Compiles Z
      (g+h+1200*(b+Fintype.card I+Fintype.card R+1)*(m+1)) ∧
      ∀ x i j, Z (x,i) (x,j) = (∑ r : P,
        U (outer C (x,r),i) (outer C (x,r),j) *
        V (inner C (x,r)) (inner C (x,r))) / Fintype.card P := by
  obtain ⟨hl,hr⟩ := address_pair (m:=m) hc
  unfold Eval at hl hr
  obtain ⟨Z,hZ,hz⟩ := corrected_average hl hr hu hv
  refine ⟨Z,hZ.mono ?_,hz⟩
  simp only [W,width_prod,width_array,width_word,Fintype.card_sum,addBudget]
  ring_nf
  omega


/-- Keep the physical mask words as the transcript workspace. This is
the diagonal before the Hadamards on those words. -/
theorem mask_diagonal {C : Matrix R I ℤ} (hc : Batch.Both C b)
    {U : Sq (W m (I ⊕ R) × W m (I ⊕ R))} {V : Sq (G × G)}
    (hu : Compiles U g) (hv : Compiles V h) :
    Compiles (diagonal (fun t : T => U (outer C t) (outer C t) * V (inner C t) (inner C t)))
      (g+h+1200*(b+Fintype.card I+Fintype.card R+1)*(m+1)) := by
  obtain ⟨hl,hr⟩ := address_pair (m:=m) hc
  unfold Eval at hl hr
  have hw := (computed_pull hl hu).mul (computed_pull hr hv)
  rw [Shifts.pull,Shifts.pull,diagonal_mul_diagonal] at hw
  refine hw.mono ?_
  simp only [W,width_prod,width_array,width_word,Fintype.card_sum,addBudget]
  ring_nf
  omega

theorem mask_factor {C : Matrix R I ℤ} (hc : Batch.Both C b)
    {U : Sq (W m (I ⊕ R) × W m (I ⊕ R))} {V : Sq (G × G)}
    (hu : Compiles U g) (hv : Compiles V h)
    (F : W m (I ⊕ R) × W m (I ⊕ R) → ℂ) (B : G × G → ℂ)
    (he : ∀ a, U a a = wave a.1 a.2 * F a)
    (he' : ∀ a, V a a = wave a.1 a.2 * B a) :
    Compiles (diagonal (fun t : T =>
      wave t.1.1 t.1.2.1 * (F (outer C t) * B (inner C t))))
      (g+h+1200*(b+Fintype.card I+Fintype.card R+1)*(m+1)) := by
  convert mask_diagonal hc hu hv using 2
  funext t
  rw [he,he',mul_mul_mul_comm,cancellation]

/-- First mask, with no shift and no inner correction. -/
theorem unshifted {C : Matrix R I ℤ} (hc : Batch.Both C b)
    {U : Sq (W m (I ⊕ R) × W m (I ⊕ R))} (hu : Compiles U g)
    (F : W m (I ⊕ R) × W m (I ⊕ R) → ℂ)
    (he : ∀ a, U a a = wave a.1 a.2 * F a) :
    Compiles (diagonal (fun t : (G × G) × P =>
      wave t.1.1 t.1.2 * F (outer C ((t.1.1,t.1.2,0),t.2))))
      (g+800*(b+Fintype.card I+Fintype.card R+1)*(m+1)) := by
  have hp : Projection (fun t : (G × G) × P => ((t.1.1,t.1.2,(0:G)),t.2)) :=
    projPair (projPair (Projection.fst.comp Projection.fst)
      (projPair (Projection.snd.comp Projection.fst) (Projection.const _))) Projection.snd
  have hw := (address_pair (m:=m) hc).1.pre hp
  unfold Eval at hw
  have hd := computed_pull hw hu
  rw [Shifts.pull] at hd
  convert hd.mono (by
    simp only [W,width_prod,width_array,width_word,Fintype.card_sum,addBudget]
    ring_nf
    omega : _ ≤ g+800*(b+Fintype.card I+Fintype.card R+1)*(m+1)) using 2
  funext t
  rw [he]
  have hz : wave (inner C ((t.1.1,t.1.2,0),t.2)).1 (inner C ((t.1.1,t.1.2,0),t.2)).2 =
      1 := by simp [inner,wave]
  have h := cancellation C t.1.1 t.1.2 0 t.2
  dsimp only at h
  rw [hz,mul_one] at h
  rw [h]

/-- On each pair of addresses the two implementation errors add.
We only need bounds on diagonal entries of the two supplied circuits. -/
theorem mask_approx {C : Matrix R I ℤ} (hc : Batch.Both C b)
    {U : Sq (W m (I ⊕ R) × W m (I ⊕ R))} {V : Sq (G × G)}
    (hu : Compiles U g) (hv : Compiles V h)
    (F : W m (I ⊕ R) × W m (I ⊕ R) → ℂ) (B : G × G → ℂ)
    {ε δ : ℝ} (hf : ∀ a, ‖F a‖ ≤ 1)
    (he : ∀ a, ‖U a a - wave a.1 a.2 * F a‖ ≤ ε)
    (he' : ∀ a, ‖V a a - wave a.1 a.2 * B a‖ ≤ δ) :
    ∃ L : T → ℂ, Compiles (diagonal L)
      (g+h+1200*(b+Fintype.card I+Fintype.card R+1)*(m+1)) ∧
      ∀ t, ‖L t - wave t.1.1 t.1.2.1 * (F (outer C t) * B (inner C t))‖ ≤ ε+δ := by
  refine ⟨_,mask_diagonal hc hu hv,?_⟩
  intro t
  let a := outer C t
  let d := inner C t
  have hd : ‖V d d‖ ≤ 1 := by
    have hh := (op_norm_iff V (by norm_num : (0:ℝ) ≤ 1)).mpr hv.contract (basis d)
    rw [len_basis,one_mul,mul_basis] at hh
    refine le_trans ?_ hh
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact single_le_sum (f:=fun i => ‖V i d‖^2) (fun _ _ => sq_nonneg _) (mem_univ d)
  have heq : wave a.1 a.2 * wave d.1 d.2 = wave t.1.1 t.1.2.1 :=
    cancellation C _ _ _ _
  rw [← heq,mul_mul_mul_comm (wave a.1 a.2)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (wave a.1 a.2 * F a * V d d) _).trans ?_
  change ‖U a a * V d d - wave a.1 a.2 * F a * V d d‖ +
    ‖wave a.1 a.2 * F a * V d d - wave a.1 a.2 * F a * (wave d.1 d.2 * B d)‖ ≤ _
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_mul (wave a.1 a.2),wave_norm,one_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hd).trans (he a))
    ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans (he' d))

end UnitaryQFT.Product.Represent
