import LinearQFT.Expanders.Mixing

/-! Count short walks into a set and bound the second moment of the hitting probability. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

abbrev Path (r : ℕ) := Fin r → Move

@[simp] theorem path_card (r : ℕ) : Fintype.card (Path r) = 8^r := by
  simp [Path]

def walk (p : ℕ) : {r : ℕ} → Path r → Equiv.Perm (Point p)
  | 0,_ => Equiv.refl _
  | _+1,a => (step p (a 0)).trans (walk p (fun j => a j.succ))

def iterate (f : Point p → ℝ) : ℕ → Point p → ℝ
  | 0 => f
  | n+1 => mix (iterate f n)

variable {p r : ℕ}

theorem walk_cons (p : ℕ) (a : Move) (l : Path r) (x : Point p) :
    walk p (Fin.cons a l) x = walk p l (step p a x) := by
  simp [walk]

theorem walk_sum (r : ℕ) (f : Point p → ℝ) (x : Point p) :
    ∑ a : Path r, f (walk p a x) = 8^r * iterate f r x := by
  induction r generalizing x with
  | zero =>
    haveI : Unique (Path 0) := inferInstanceAs (Unique (Fin 0 → Move))
    simp [walk,iterate]
  | succ r ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Move))
      (fun a => f (walk p a x)),Fintype.sum_prod_type]
    change (∑ a : Move, ∑ l : Path r, f (walk p (Fin.cons a l) x)) = _
    simp only [walk_cons,ih,← mul_sum,iterate,mix,pow_succ]
    ring

theorem iterate_sum (f : Point p → ℝ) (r : ℕ) : ∑ x, iterate f r x = ∑ x, f x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate,mix_sum,ih]

theorem iterate_sub (f : Point p → ℝ) (c : ℝ) (r : ℕ) :
    iterate (fun x => f x-c) r = fun x => iterate f r x-c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext x
    rw [iterate,ih,mix_sub,iterate]

theorem iterate_energy (f : Point p → ℝ) (hf : ∑ x, f x = 0) (r : ℕ) :
    ∑ x, iterate f r x ^ 2 ≤ decay^r * ∑ x, f x^2 := by
  induction r with
  | zero => simp [iterate]
  | succ r ih =>
    rw [iterate,pow_succ',mul_assoc]
    exact (contract _ ((iterate_sum f r).trans hf)).trans
      (mul_le_mul_of_nonneg_left ih decay_pos.le)

def hit (H : Finset (Point p)) (x : Point p) : ℝ := if x ∈ H then 1 else 0

def area (p : ℕ) : ℝ := Fintype.card (Point p)

theorem area_pos (p : ℕ) : 0 < area p := by unfold area; positivity

theorem hit_sum (H : Finset (Point p)) : ∑ x, hit H x = H.card := by
  simp [hit,sum_ite_mem]

theorem hit_square (H : Finset (Point p)) : ∑ x, hit H x ^ 2 = H.card := by
  simp [hit,ite_pow,sum_ite_mem]

theorem variance (f : Point p → ℝ) (c : ℝ) :
    ∑ x, (f x-c)^2 = (∑ x, f x^2) - 2*c*(∑ x, f x) + area p*c^2 := by
  simp [sub_sq, area, sum_add_distrib, sum_sub_distrib,← sum_mul,← mul_sum]
  ring

theorem hit_bound (H : Finset (Point p)) (r : ℕ) :
    ∑ x, iterate (hit H) r x ^ 2 ≤ (H.card:ℝ)^2 / area p + decay^r * H.card := by
  let c := (H.card:ℝ)/area p
  have ha := area_pos p
  have hm : area p*c = H.card := mul_div_cancel₀ _ ha.ne'
  have he : ∑ x, (hit H x - c) = 0 := by
    rw [sum_sub_distrib,hit_sum,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr hm.symm
  have hv := iterate_energy _ he r
  rw [iterate_sub,variance,iterate_sum,variance,hit_sum,hit_square] at hv
  have h₁ : area p*c^2 = c * H.card := by rw [← hm]; ring
  have h₂ : c * H.card = (H.card:ℝ)^2 / area p := by unfold c; ring
  have h₃ : 0 ≤ decay^r * (c*H.card) := by have := decay_pos; unfold c; positivity
  rw [h₁] at hv
  rw [← h₂]
  linarith

end LinearQFT.Expanders
