import UnitaryQFT.Product.TicketCount

/-! To sample a monomial we first choose a degree and a padded list
of labels. An independent test supplies the remaining factor in the
probability of that monomial. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Encoding
open scoped Classical
variable {s p q : ℕ} {Z : Type}

def pick (test : Terms s p q → Z → Prop) (a : Packed s q × Z) : Option (Terms s p q) :=
  if h : ∃ j, allocated j a.1 ∧ test j a.2 then some h.choose else none

theorem picked (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s)
    (test : Terms s p q → Z → Prop) (a : Packed s q × Z) (j : Terms s p q) :
    pick test a = some j ↔ allocated j a.1 ∧ test j a.2 := by
  unfold pick
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun hj =>
      allocation_unique hp hq hs h.choose_spec.1 hj.1⟩
  next h => exact iff_of_false (by simp) (fun hj => h ⟨j,hj⟩)

def hit (p : Prop) : ℝ := if p then 1 else 0

def sampleMean {X : Type} [Fintype X] (f : X → Prop) : ℝ :=
  (∑ x, hit (f x)) / Fintype.card X

theorem pick_mean [Fintype Z] [Nonempty Z] (hp : p = 8*q) (hq : 4 ≤ q) (hs : p ≤ s)
    (test : Terms s p q → Z → Prop) (j : Terms s p q) :
    sampleMean (fun z => pick test z = some j) * (2*(factor s j.1.val:ℝ)) =
      sampleMean (test j) := by
  have hc : (0:ℝ) < Fintype.card (Packed s q) := by exact_mod_cast Fintype.card_pos
  have hz : (0:ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  unfold sampleMean
  have hf : (∑ z : Packed s q × Z, hit (pick test z = some j)) =
      (∑ x, if allocated j x then (1:ℝ) else 0) * (∑ y, hit (test j y)) := by
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : allocated j x <;> simp [hit,picked hp (by omega) hs,h]
  rw [hf,Fintype.card_prod,Nat.cast_mul]
  have ha := allocation_count hq (by omega) j
  field_simp
  linear_combination (∑ y, hit (test j y)) * ha

theorem draw [Fintype Z] [Nonempty Z] [Reg Z]
    {b c a : ℕ} (hp : p = 8*q) (hq : q = paperWidth s) (h₀ : 4 ≤ q) (hs : p ≤ s)
    (test : Terms s p q → Z → Prop) (hw : width (Packed s q × Z) ≤ a)
    (ht : ∀ j, |sampleMean (test j) - 2 * (factor s j.1.val:ℝ) * ‖amplitude j‖| ≤
      1/(2:ℝ)^(29*s)) {f : Packed s q × Z → Packed s q} (hf : Computes f c)
    (he : ∀ z, Encodes (pick test z) (f z))
    (hr : Computes (readAt (s:=s) (q:=q)) b) :
    Sampler s p q (a+c+2*b+298400*s+180) := by
  obtain ⟨e,hew,_⟩ := word_wiring (Packed s q × Z)
  have hc := hf.pre (show Projection e from fun j => .inr (hew j))
  have hsamp : Sampler s p q (width (Packed s q × Z)+c+2*b+298400*s+180) := by
    refine sampler_of_labels hp hq hs hr (r:=fun z => pick test (e z)) hc
      (fun z => he (e z)) ?_
    intro j
    have hu : frequency (fun z => pick test (e z)) j =
        sampleMean (fun z => pick test z = some j) := by
      unfold frequency sampleMean
      have hh := Fintype.card_congr e.symm
      rw [hh,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
      congr 1
      refine Eq.trans ?_ (e.sum_comp (fun z => hit (pick test z = some j)))
      exact sum_congr rfl fun z _ => by unfold hit; split <;> simp_all only
    rw [hu]
    have hm : 1 ≤ 2*(factor s j.1.val:ℝ) := by
      have h : 0 < factor s j.1.val := by unfold factor; split <;> positivity
      have hh : (1:ℝ) ≤ factor s j.1.val := by exact_mod_cast h
      linarith
    refine (le_mul_of_one_le_right (abs_nonneg _) hm).trans ?_
    rw [← abs_of_pos (zero_lt_one.trans_le hm),← abs_mul,sub_mul,pick_mean hp h₀ hs,
      mul_comm ‖amplitude j‖]
    exact ht j
  obtain ⟨t,ht',r,y,hy,hy',hc'⟩ := hsamp
  exact ⟨t,by omega,r,y,hy,hy',hc'.mono (by omega)⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
