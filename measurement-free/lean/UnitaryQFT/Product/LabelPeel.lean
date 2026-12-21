import UnitaryQFT.Product.BaseGraph

/-! A sparse half-compactor for multiselection. Each sender owns twice
as many slots as a receiver. It can retire when enough of its ports
lead to light receivers. We first bound the number of rounds, using
the spectral estimate of Appendix H. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {d r : ℕ}

def supp {J : Type} [Fintype J] (x : J → Bool) := univ.filter (fun i => x i = true)

@[simp] theorem mem_supp {J : Type} [Fintype J] (x : J → Bool) (i : J) :
    i ∈ supp x ↔ x i = true := by simp [supp]

abbrev Mask (d : ℕ) := Fin d → Bool
variable (σ : Fin d → Equiv.Perm I)

def incoming {A : Type} (x : I → A) (v : I) (j : Fin d) := x (σ j v)
def outgoing {A : Type} (x : I → A) (u : I) (j : Fin d) := x ((σ j).symm u)

def light (r : ℕ) (x : I → Bool) (v : I) :=
  decide ((supp (incoming σ x v)).card ≤ r)

def openPorts (r : ℕ) (x : I → Bool) := outgoing σ (light σ r x)

def next (r : ℕ) (x : I → Bool) (u : I) :=
  x u && decide ((supp (openPorts σ r x u)).card < 2*r)

omit [DecidableEq I] in
theorem few_heavy [Nonempty I] (hg : Base.Good σ) (hd : d = 8*r) (hr : 2048 ≤ r)
    (x : I → Bool) (hx : 16*(supp x).card ≤ Fintype.card I) :
    4*(supp (fun i => !(light σ r x i))).card ≤ (supp x).card := by
  let U := supp x
  let V := supp (fun i => !(light σ r x i))
  let f (i : I) := ∑ j, Net.centered U (σ j i)
  have he : ∑ i ∈ V, (f i)^2 ≤ 9 * (d:ℝ) * U.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ => sq_nonneg _)).trans
      ((hg _ (Net.centered_sum U)).trans
        (mul_le_mul_of_nonneg_left (Net.centered_energy U) (by positivity)))
  have ht : (d:ℝ) * ((U.card:ℝ) / Fintype.card I) ≤ r/2 := by
    have hu : 16*(U.card:ℝ) ≤ Fintype.card I := by exact_mod_cast hx
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),hd]
    push_cast
    nlinarith
  have ha (v : I) (hv : v ∈ V) : (r:ℝ)/2 ≤ f v := by
    have hl : r < (supp (incoming σ x v)).card := by simpa [V,light] using hv
    have h₁ : (r:ℝ) < (supp (incoming σ x v)).card := by exact_mod_cast hl
    have h₂ : f v = (supp (incoming σ x v)).card - (d:ℝ)*(U.card/Fintype.card I) := by
      simp only [f,Net.centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        U,supp,incoming]
      simp
    rw [h₂]
    linarith
  have hm := (sum_le_sum (s:=V) (f:=fun _ => ((r:ℝ)/2)^2)
    (fun i hi => pow_le_pow_left₀ (by positivity) (ha i hi) 2)).trans he
  rw [sum_const,nsmul_eq_mul,hd] at hm
  push_cast at hm
  have hr' : (2048:ℝ) ≤ r := by exact_mod_cast hr
  have hc : (4:ℝ) * V.card ≤ U.card := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (r:ℝ))
    have hb : (r:ℝ) * V.card * 2048 ≤ (r:ℝ) * V.card * r :=
      mul_le_mul_of_nonneg_left hr' (by positivity)
    nlinarith only [hm,hb,show 0 ≤ (r:ℝ)*V.card by positivity]
  exact_mod_cast hc

theorem shrink [Nonempty I] (hg : Base.Good σ) (hd : d = 8*r) (hr : 2048 ≤ r)
    (x : I → Bool) (hx : 16*(supp x).card ≤ Fintype.card I) :
    2*(supp (next σ r x)).card ≤ (supp x).card := by
  let V := supp (fun i => !(light σ r x i))
  let U := supp (next σ r x)
  let y (u : I) := (univ.filter fun j => (σ j).symm u ∈ V).card
  have he : ∑ u, y u = d*V.card := by
    simp only [y,card_filter]
    rw [sum_comm]
    have hh (j : Fin d) : (∑ u, if (σ j).symm u ∈ V then (1:ℕ) else 0) = V.card := by
      rw [Equiv.sum_comp (σ j).symm (fun u => if u ∈ V then (1:ℕ) else 0)]
      simp
    simp [hh]
  have hl (u : I) (hu : u ∈ U) : 4*r ≤ y u := by
    have h : (supp (openPorts σ r x u)).card < 2*r := by
      simp [U,next] at hu
      exact hu.2
    have heq : y u + (supp (openPorts σ r x u)).card = d := by
      simp only [y,supp,card_filter,← sum_add_distrib]
      convert sum_const (s:=(univ : Finset (Fin d))) (1:ℕ) using 1
      · apply sum_congr rfl
        intro j _
        cases hh : light σ r x ((σ j).symm u) <;> simp [V,openPorts,outgoing,hh]
      · simp
    omega
  have hh := (sum_le_sum (s:=U) (f:=fun _ => 4*r) hl).trans
    ((sum_le_sum_of_subset (subset_univ U)).trans_eq he)
  rw [sum_const,smul_eq_mul,hd] at hh
  have hf : 4*V.card ≤ (supp x).card := few_heavy σ hg hd hr x hx
  change 2*U.card ≤ _
  apply le_of_mul_le_mul_left _ (by omega : 0 < 2*r)
  nlinarith

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
