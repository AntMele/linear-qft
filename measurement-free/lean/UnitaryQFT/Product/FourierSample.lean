import UnitaryQFT.Product.FairSample

/-! Simultaneous cancellation of a finite collection of characters. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Real
open scoped Classical
variable {A J : Type} [Fintype A] [Fintype J] {d g : ℕ}

def coord (p : Bool × Bool) (z : ℂ) : ℝ :=
  if p.1 then (if p.2 then z.re else -z.re) else (if p.2 then z.im else -z.im)

theorem coord_small (p : Bool × Bool) (z : ℂ) (h : ‖z‖ ≤ 1) : |coord p z| ≤ 1 := by
  rcases p with ⟨_|_,_|_⟩ <;> simp [coord] <;> first | exact (Complex.abs_re_le_norm _).trans h | exact (Complex.abs_im_le_norm _).trans h

theorem coord_sum (p : Bool × Bool) (f : A → ℂ) :
    ∑ a, coord p (f a) = coord p (∑ a, f a) := by
  rcases p with ⟨_|_,_|_⟩ <;> simp [coord,Complex.re_sum,Complex.im_sum]

theorem coord_bound (z : ℂ) {t : ℝ} (h : ∀ p, coord p z < t) : ‖z‖ ≤ 2*t := by
  have hr : |z.re| ≤ t := abs_le.mpr ⟨neg_le.mp (h (true,false)).le,(h (true,true)).le⟩
  have hi : |z.im| ≤ t := abs_le.mpr ⟨neg_le.mp (h (false,false)).le,(h (false,true)).le⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem simultaneous_norm [Nonempty A] (f : J → A → ℂ)
    (hf : ∀ j a, ‖f j a‖ ≤ 1) (hs : ∀ j, ∑ a, f j a = 0)
    (hg : 0 < g) (hd : g^2 ≤ d) (hc : 4*(Fintype.card J:ℝ) < exp ((g:ℝ)^2/32)) :
    ∃ x : Fin d → A, ∀ j, ‖∑ i, f j (x i)‖ ≤ g*√d := by
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  let r := (g:ℝ)/(8*√d)
  let t := (g:ℝ)*√d/2
  have hr : 2*r ≤ 1 := by
    have hg' : (g:ℝ) ≤ √d := by
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast hd)
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have he : (d:ℝ)*(2*r^2)-r*t = -((g:ℝ)^2/32) := by
    unfold r t
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨x,hx⟩ := simultaneous (d := d) (fun u : J × (Bool × Bool) => fun a => coord u.2 (f u.1 a))
    (fun u a => coord_small _ _ (hf _ _))
    (fun u => by rw [coord_sum,hs]; simp [coord])
    r t (by unfold r; positivity) hr (by
      rw [he,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
      simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,one_mul]
      linarith)
  refine ⟨x,fun j => ?_⟩
  apply le_trans (coord_bound (t := t) _ ?_)
  · unfold t; linarith
  intro p
  rw [← coord_sum]
  exact hx (j,p)

end UnitaryQFT.Product.Cyclic.Sample
