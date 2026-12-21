import UnitaryQFT.Encoding.Rare

/-! A single constant group width and a single positive relative cutoff
suffice for all large batches. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {I R O K : Type} [Fintype I] [Fintype R] [Fintype O] [Fintype K]
  {α β η : ℝ} {d C k s r : ℕ} {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}

theorem smaller_cutoff (hc : Codes α C G H E) (h : β ≤ α) : Codes β C G H E := by
  have he : Batch.cutoff β (Fintype.card I) ≤ Batch.cutoff α (Fintype.card I) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))
  exact ⟨hc.input_size,hc.groups_size,hc.extra_size,hc.group_cost,hc.extra_cost,
    fun x hx => lt_of_le_of_lt he (hc.group_distance x hx),
    fun x hx => lt_of_le_of_lt (Nat.mul_le_mul_left 2 he) (hc.extra_distance x hx),
    hc.zero_rows⟩

theorem dimension [Nonempty I] (hc : Codes α C G H E) :
    α * Fintype.card I ≤ (3:ℝ) * Fintype.card (Group R) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hu : supp 1 (fun _ : I ⊕ I => (1:ℤ)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨Sum.inl i,by norm_num [supp]⟩
  have h := (hc.group_distance _ hu).trans_le (card_le_univ _)
  have he : Fintype.card (Groups R) = 3 * Fintype.card (Group R) := by simp [Groups,Group]
  rw [he] at h
  have hw : α * Fintype.card I < (Batch.cutoff α (Fintype.card I) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  exact hw.le.trans (by exact_mod_cast h)

def subrate (α : ℝ) (k : ℕ) : ℝ := min α (1 / (k:ℝ)^2)

theorem subrate_rate (hα : 0 < α) (hη : 0 < η) (C d : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < subrate α k ∧
      (((3*C+8)*(2*d) : ℕ) : ℝ) * 3 ≤ η*α*k := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((((3*C+8)*(2*d) : ℕ) : ℝ)*3 / (η*α))
  refine ⟨b+1,by omega,by unfold subrate; positivity,?_⟩
  rw [mul_comm (η*α)]
  exact ((div_lt_iff₀ (by positivity)).mp hb).le.trans
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

theorem supported_budget (hα : 0 < α) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ r) (C : ℕ) :
    let n := C*r/k+1
    let t := Batch.cutoff (subrate α k) r
    C*r ≤ n*k ∧ (3*(n+k*t)+3*s+t)*k ≤ (3*C+8)*r := by
  intro n t
  have hn : n*k ≤ C*r+k := by
    unfold n
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hk' : k ≤ r := (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*s)).trans hr
  have htt : (t:ℝ) ≤ 1/(k:ℝ)^2*r :=
    (Nat.floor_le (by unfold subrate; positivity : 0 ≤ subrate α k * (r:ℝ))).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at htt
  have ht : t*k^2 ≤ r := by exact_mod_cast htt
  have ht' : t*k ≤ r := (Nat.mul_le_mul_left _ (by nlinarith : k ≤ k^2)).trans ht
  constructor
  · have hh := Nat.mod_add_div (C*r) k
    have hl := Nat.mod_lt (C*r) hk
    unfold n
    rw [mul_comm (_+1) k, mul_add, mul_one]
    omega
  · nlinarith

variable [DecidableEq I] [Nonempty I] [Nonempty R] [DecidableEq K] [DecidableEq R]
  [DecidableEq O] {A : Matrix O (Group R) ℤ}

omit [DecidableEq I] in
theorem enough_rows (hc : Codes α C G H E) (ha : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R))
    (hα : 0 < α) (hη : 0 < η) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : (((3*C+8)*(2*d) : ℕ) : ℝ) * 3 ≤ η*α*k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) :
    Rare s (Batch.cutoff (subrate α k) (Fintype.card I)) K (allGroups A)
      (repeatRows (repeatNext (cyclic R O))) (occupied A) := by
  obtain ⟨hn,ht⟩ := supported_budget hα hk hs hr C
  have hs' := Nat.lt_two_pow_self (n:=3*s)
  refine grouped_rare ha hl hd hk (hc.groups_size.trans hn) (hc.extra_size.trans hn)
    hs'.le ?_
  have hdim := dimension hc
  generalize 3*(_+k*_)+3*s+_ = z at ht ⊢
  have ht' : (z:ℝ)*k ≤ (3*(C:ℝ)+8)*Fintype.card I := by exact_mod_cast ht
  push_cast at he ⊢
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k * 3 by positivity)
  calc
    _ = (z*k)*(2*(d:ℝ))*3 := by ring
    _ ≤ ((3*C+8)*(Fintype.card I:ℝ))*(2*d)*3 := by gcongr
    _ = ((3*(C:ℝ)+8)*(2*d)*3)*Fintype.card I := by ring
    _ ≤ (η*α*k)*Fintype.card I := by gcongr
    _ = η*(α*Fintype.card I)*k := by ring
    _ ≤ η*(3*(Fintype.card (Group R):ℝ))*k := by gcongr
    _ = _ := by ring

end UnitaryQFT.Encoding
