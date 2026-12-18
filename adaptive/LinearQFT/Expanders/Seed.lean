import LinearQFT.Expanders.Local

/-! Choose all constants and the finite local table once, independently of the torus size. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

abbrev Axis := Fin 32
abbrev Label (r : ℕ) := Axis → Path r
abbrev Column (p r : ℕ) := Point p × Label r

def slots (r : ℕ) := Fintype.card (Label r)

theorem slots_power (r : ℕ) : slots r = 2^(96*r) := by
  unfold slots Label Axis
  rw [Fintype.card_fun,path_card, Fintype.card_fin,
    show (8:ℕ) = 2^3 by decide, ← pow_mul,← pow_mul]
  congr 1; omega

theorem slots_pos (r : ℕ) : 0 < slots r := by rw [slots_power]; positivity

def bins (r : ℕ) := 2^(96*r-12)

theorem bins_pos (r : ℕ) : 0 < bins r := by unfold bins; positivity

theorem bins_eq {r : ℕ} (hr : 0 < r) : slots r = 4096 * bins r := by
  rw [slots_power,bins,show (4096:ℕ) = 2^12 by decide,← pow_add]
  congr 1; omega

def μ := Local.radius^2/4096

theorem mu_pos : 0 < μ := by have := Local.radius_pos; unfold μ; positivity

theorem mu_le : μ ≤ 1 := by
  unfold μ
  nlinarith [Local.radius_pos,Local.radius_small]

structure Seed where
  r : ℕ
  positive : 0 < r
  tiny : decay^r ≤ Local.radius/4096
  table : Local.Table (Label r) (bins r)
  good : Local.Good table

theorem seed_exists : Nonempty Seed := by
  have hp := Local.radius_pos
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < Local.radius / 4096) decay_lt
  have he : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hr
    linarith [Local.radius_small]
  obtain ⟨g,hg⟩ := Local.enough _ _ (bins_pos r) (bins_eq he)
  exact ⟨⟨r,he,hr.le,g,hg⟩⟩

theorem card_point (p : ℕ) : Fintype.card (Point p) = 2^(2*p) := by
  unfold Point
  rw [Fintype.card_prod,card_word,← pow_add,two_mul]

theorem card_column (p r : ℕ) : Fintype.card (Column p r) = 2^(2*p) * slots r :=
  (Fintype.card_prod _ _).trans (congrArg (· * slots r) (card_point p))

end LinearQFT.Expanders
