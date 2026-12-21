import UnitaryQFT.Encoding.SelectorRows

/-!
Cost of generating a main term, a valid subtraction or a rejection.
All constants, the group size k and the cutoff fraction are fixed
before the number of input pairs and the precision are chosen.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {I R O K : Type} [Fintype I] [Fintype R] [Fintype O] [Fintype K]
    {α η : ℝ} {d C k s r : ℕ} {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}

def familyCost (C d r : ℕ) :=
  200000*(d+1)*(C+1)*r*(countWidth (5*(C+1)*r)+1)

theorem skewCost_le (hc : Codes α C G H E)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R)) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) :
    skewCost R K O s k (d*Fintype.card (Group R)) ≤ familyCost C d (Fintype.card I) := by
  let L := (C+1)*Fintype.card I
  have hk' : k ≤ Fintype.card I := (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*s)).trans hr
  have hs' : s ≤ Fintype.card I :=
    (show s ≤ 3*s by omega).trans ((Nat.le_mul_of_pos_left _ hk).trans hr)
  have he : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hm := hc.groups_size
  have hK := hc.extra_size
  have hg : Fintype.card (Group R) ≤ Fintype.card (Groups R) := by
    change Fintype.card (Group R) ≤ Fintype.card (Fin 3 × Group R)
    simp only [Group,Fintype.card_prod,Fintype.card_fin];omega
  have hL : L = C*Fintype.card I + Fintype.card I := by unfold L; ring
  have hg' := Nat.mul_le_mul_left d (show Fintype.card (Group R) ≤ L by omega)
  have hn : panelCount R K k * k ≤ 5*L := by
    unfold panelCount ceilGroups
    refine (Nat.div_mul_le_self _ _).trans ?_
    unfold Sparse.length
    omega
  have hn' := Nat.le_mul_of_pos_right (panelCount R K k) hk
  have hi : Fintype.card (Groups R) ≤ 5*L := by omega
  have hd : countWidth (panelCount R K k*k) + countWidth (Fintype.card (Groups R)) + 1 ≤
      2*(countWidth (5*L)+1) := by
    have hu : countWidth (panelCount R K k*k) ≤ countWidth (5*L) :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1)
    have hv : countWidth (Fintype.card (Groups R)) ≤ countWidth (5*L) :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hi 1)
    omega
  have hb : rowBudget R O (d*Fintype.card (Group R)) ≤ 1400*((d+1)*L) := by
    unfold rowBudget
    rw [add_mul,one_mul];omega
  have hc' : panelCount R K k*k + panelCount R K k + k + Nat.clog 2 s +
      Fintype.card (Groups R) + 1 ≤ 14*L := by omega
  unfold skewCost controlCost
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 hb)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6000 hc') hd)).trans ?_
  unfold familyCost
  rw [mul_assoc 5, mul_assoc (200000*(d+1))]
  change _ ≤ 200000*(d+1)*L*(countWidth (5*L)+1)
  ring_nf
  omega

theorem choose_group_size (hα : 0 < α) (hη : 0 < η) (C d : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < subrate α k ∧
      (((4*C+10)*(2*d) : ℕ) : ℝ)*3 ≤ η*α*k := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((((4*C+10)*(2*d) : ℕ) : ℝ)*3 / (η*α))
  refine ⟨b+1,by omega,by unfold subrate; positivity,?_⟩
  rw [mul_comm (η*α)]
  exact ((div_lt_iff₀ (by positivity)).mp hb).le.trans
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

/-- Uniform parameter and gate bounds for the choice of a term. The
subsequent production of the shifted words and their signs is separate. -/
theorem physical_selectors :
    ∃ (C d k : ℕ) (β η : ℝ) (hk : 0 < k), 0 < β ∧ 0 < η ∧
    ∀ (I : Type) [Fintype I] [Nonempty I],
    ∃ (R K O : Type) (_ : Fintype R) (_ : Fintype K) (_ : Fintype O)
      (_ : DecidableEq R) (_ : DecidableEq K) (_ : DecidableEq O) (_ : Nonempty R)
      (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ) (A : Matrix O (Group R) ℤ),
      Codes β C G H E ∧ Distance η A ∧ Both A (d*Fintype.card (Group R)) ∧
      Fintype.card O ≤ d*Fintype.card (Group R) ∧
      ∀ s : ℕ, 1 ≤ s → k*(3*s) ≤ Fintype.card I →
      let t := Batch.cutoff β (Fintype.card I)
      let f := skewSelector (K:=K) A s t hk
      let l := familyCost C d (Fintype.card I)
      let e := layout (Groups R) (Groups R) K hk
      Rare s t K (allGroups A) (repeatRows (repeatNext (cyclic R O))) (occupied A) ∧
      Computes f l ∧ Alphabet (move (write f)) (9*l) l ∧
      ∀ V : Option (Term (Nat.clog 2 s) (Groups R) (Groups R) K) → ℂ,
        (∑ u, value V (assignedTerm e (f u))) =
          (2:ℂ)^budget (Nat.clog 2 s) (panelCount R K k) k (Fintype.card (Groups R)) *
          ((3/4:ℂ) * (V none + ∑ x ∈ terms (Nat.clog 2 s) s t (occupied A) K,
            V (some x) / 2^(occupied A x.2.1).card)) := by
  classical
  obtain ⟨α,C,hα,enc⟩ := codes_exist
  obtain ⟨η,d,hη,lin⟩ := linear_encoder
  obtain ⟨k,hk,hβ,he⟩ := choose_group_size hα hη C (d+1)
  refine ⟨C,d+1,k,subrate α k,η,hk,hβ,hη,?_⟩
  intro I _ _
  obtain ⟨R,K,fr,fk,G,H,E,hc⟩ := enc I
  letI : Nonempty R := groups_nonempty hc
  obtain ⟨O,fo,A,hl,ha,hdist⟩ := lin (Group R)
  have he' : (((3*C+8)*(2*(d+1)) : ℕ) : ℝ)*3 ≤ η*α*k := by
    refine le_trans ?_ he
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))) (by norm_num)
  have hsize := Nat.mul_le_mul_right (Fintype.card (Group R)) (Nat.le_succ d)
  have hl' := hl.trans hsize
  have ha' := ha.mono hsize
  have hd : 1 ≤ d+1 := by omega
  refine ⟨R,K,O,fr,fk,fo,inferInstance,inferInstance,inferInstance,inferInstance,
    G,H,E,A,smaller_cutoff hc (min_le_left _ _),hdist,ha',hl',?_⟩
  intro s hs hr t f l e
  have hu := supported_counts hc hdist hl' hα hη hd hk he hs hr
  have ⟨hf,hg⟩ := skew_selector hc hdist hl' ha'.1 hα hη hd hk he hs hr
  have hb := skewCost_le hc hl' hk hs hr
  refine ⟨enough_rows hc hdist hl' hα hη hd hk he' hs hr,
    hf.mono hb,hg.mono (Nat.mul_le_mul_left 9 hb) hb,?_⟩
  intro V
  exact selector_mean e s (occupied A) V (t:=t) (m:=Fintype.card (Groups R))
    (fun S hS _ => hu S hS)

end UnitaryQFT.Encoding.Sparse
