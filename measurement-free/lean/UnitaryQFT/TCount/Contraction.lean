import UnitaryQFT.TCount.Strings

/-! Deferring the contraction ⟨0| + exp(iπ/4)⟨1| on each recorded qubit.
This representation is of an individual output vector. It does not change
the probabilities used to average the costs of different runs. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open Precision (rt rt_sq rt_ne Scaled t_sq t_pos)

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] {k : ℕ}

def phase : ℂ := (1 + Complex.I) / rt

theorem phase_unit : conj phase * phase = 1 := by
  have hc : conj rt = rt := Complex.conj_ofReal _
  simp only [phase,map_div₀,map_add,map_one,Complex.conj_I,hc,div_mul_div_comm]
  rw [← sq,rt_sq]
  linear_combination -(1/2:ℂ) * Complex.I_sq

theorem phase_norm : ‖phase‖ = 1 := by
  have h := phase_unit
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at h
  have he : ‖phase‖^2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg phase]

def foldBit (c : ℂ) (v : Ket (A × Bool)) : Ket A :=
  fun x => v (x,false) + c * v (x,true)

omit [DecidableEq A] in
theorem foldBound {c : ℂ} (h : ‖c‖ = 1) (v : Ket (A × Bool)) :
    len (foldBit c v)^2 ≤ 2 * len v ^2 := by
  rw [len_sq,len_sq_fibers,Fintype.sum_bool,len_sq,len_sq,← sum_add_distrib,mul_sum]
  apply sum_le_sum; intro x _
  have hx := norm_add_le (v (x,false)) (c * v (x,true))
  rw [norm_mul,h,one_mul] at hx
  unfold foldBit
  nlinarith [sq_nonneg (‖v (x,true)‖ - ‖v (x,false)‖),
    norm_nonneg (v (x,false) + c*v (x,true))]

namespace Frame
variable (F : Frame A J)

theorem fold_ev (v : Ket (A × Bool)) (j : J) {d : ℂ}
    (hd : d^2 = 2) (hc : conj d = d) :
    ev (F.op j) (foldBit ((1 + Complex.I)/d) v) =
      ev ((F.pair bitFrame).op (j,idA)) v +
      (ev ((F.pair bitFrame).op (j,xA)) v -
        ev ((F.pair bitFrame).op (j,yA)) v)/d := by
  have hn : d ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have eta : (1 + -Complex.I) * (1 + Complex.I) = d^2 := by
    rw [hd]; linear_combination -Complex.I_sq
  have aux (l : Axis) : ev ((F.pair bitFrame).op (j,l)) v =
      ∑ x, ∑ y, ∑ a, ∑ b, conj (v (x,a)) * (F.op j x y * sigma l a b) * v (y,b) := by
    rw [ev_sum,Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    rfl
  rw [ev_sum,aux,aux,aux,← sum_sub_distrib,sum_div,← sum_add_distrib]
  apply sum_congr rfl; intro x _
  rw [← sum_sub_distrib,sum_div,← sum_add_distrib]
  apply sum_congr rfl; intro y _
  simp only [Fintype.sum_bool,foldBit,map_add,map_mul,map_div₀,map_one,Complex.conj_I,hc]
  simp [sigma]
  field_simp
  linear_combination conj (v (x,true)) * F.op j x y * v (y,true) * eta

/-- An unnormalized output with k deferred T contractions. -/
inductive Prepared : {A J : Type} → [Fintype A] → [DecidableEq A] → [Fintype J] →
    Frame A J → ℕ → Ket A → Prop where
  | start {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] {F : Frame A J} {v : Ket A}
      (h : F.Stable v) : Prepared F 0 v
  | step {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] {F : Frame A J}
      {v : Ket (A × Bool)} {k : ℕ}
      (h : Prepared (F.pair bitFrame) k v) : Prepared F (k+1) (foldBit phase v)

theorem fold_propagate {v : Ket (A × Bool)} (j : J)
    (h : ∀ l, (F.pair bitFrame).r v (j,l) = 0) : F.r (foldBit phase v) j = 0 := by
  have hz (l) := (F.pair bitFrame).cr v (j,l)
  have he (l) : ev ((F.pair bitFrame).op (j,l)) v = 0 := by rw [← hz,h]; rfl
  rw [r,phase,F.fold_ev v j rt_sq (Complex.conj_ofReal _),he,he,he]
  simp

theorem fold_support (v : Ket (A × Bool)) :
    (F.supp (foldBit phase v)).card ≤ ((F.pair bitFrame).supp v).card := by
  classical
  apply le_trans _ (card_image_le (s:=(F.pair bitFrame).supp v) (f:=Prod.fst))
  apply card_le_card
  intro j hj
  rw [F.mem_supp] at hj
  obtain ⟨l,hl⟩ := not_forall.mp (mt (F.fold_propagate j) hj)
  exact mem_image.mpr ⟨(j,l),by simpa using hl,rfl⟩

theorem Prepared.support {F : Frame A J} {v : Ket A} (h : Prepared F k v) :
    (F.supp v).card ≤ Fintype.card A * 2^k := by
  induction h with
  | start h => simpa using stable_card _ h
  | step h ih =>
    refine (fold_support _ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_bool] at ih
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using ih

theorem scale_r (v : Ket A) (c : ℂ) (j : J) : F.r (c • v) j = ‖c‖^2 * F.r v j := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,F.cr,F.cr,ev_scale]

theorem Prepared.scale {F : Frame A J} {v : Ket A} (h : Prepared F k v) (c : ℂ) :
    Prepared F k (c • v) := by
  induction h with
  | @start A J _ _ _ F v hv =>
    apply Prepared.start
    intro j
    rw [scale_r,len_smul,mul_pow]
    rcases hv j with he|he|he <;> simp [he]
  | @step A J _ _ _ F v k _ ih =>
    have he : c • foldBit phase v = foldBit phase (c • v) := by
      funext a; simp [foldBit]; ring
    rw [he]; exact Prepared.step ih

theorem Prepared.zero {F : Frame A J} {v : Ket A} (h : Prepared F 0 v) :
    F.Stable v := by
  cases h with | start hv => exact hv

/-- The scale s removes the probability of the underlying stabilizer
history. The same scale is used in both real embeddings of ℚ(√2). -/
theorem Prepared.arithmetic {F : Frame A J} {v : Ket A} (h : Prepared F k v) :
    ∃ (s : ℝ) (w : Ket A), 0 < s ∧ len v ^2 ≤ 2^k*s ∧ len w ^2 ≤ 2^k*s ∧
      ∀ j, Scaled k (ev (F.op j) v / s) (ev (F.op j) w / s) := by
  induction h with
  | @start A J _ _ _ F v hv =>
    by_cases hz : len v = 0
    · refine ⟨1,v,by norm_num,by simp [hz],by simp [hz],fun j => ?_⟩
      have he := F.bound v j
      simp [hz] at he
      simpa [← F.cr,he] using Scaled.int 0
    refine ⟨len v ^ 2,v,by positivity,by simp,by simp,fun j => ?_⟩
    have hc : (len v : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz)
    rw [← F.cr]
    rcases hv j with he|he|he
    · simpa [he] using Scaled.int 0
    · simpa [he, hc] using Scaled.int 1
    · simpa [he,neg_div,hc] using Scaled.int (-1)
  | @step A J _ _ _ F v k _ ih =>
    obtain ⟨s,w,hs,hv,hw,he⟩ := ih
    refine ⟨s,foldBit (-phase) w,hs,?_,?_,fun j => ?_⟩
    · refine (foldBound phase_norm v).trans ?_
      rw [pow_succ _ k]; linarith
    · refine (foldBound (c:=-phase) (by rw [norm_neg,phase_norm]) w).trans ?_
      rw [pow_succ _ k]; linarith
    have hd : -phase = (1 + Complex.I)/(-rt) := by rw [div_neg]; rfl
    rw [hd,phase,F.fold_ev v j rt_sq (Complex.conj_ofReal _),
      F.fold_ev w j (by rw [neg_sq,rt_sq]) (by rw [map_neg,Complex.conj_ofReal])]
    convert (he (j,idA)).succ.add ((he (j,xA)).sub (he (j,yA))).divide using 1 <;> ring

end Frame
