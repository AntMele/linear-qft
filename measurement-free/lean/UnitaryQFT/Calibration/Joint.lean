import UnitaryQFT.Calibration.InverseInputs

/-! Classical table generation at a common subword width. The two
lists are the circuits in Appendices G and I. The generation time
proved here starts when these lists have been supplied. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
open Twirl

structure Lists (s : ℕ) where
  width : ℕ
  work : ℕ
  scratch : ℕ
  product : List (Gate width)
  fourier : List (Gate (s+work+scratch))

structure Lists.Valid (L : Lists s) (C : ℕ) : Prop where
  left : 2*s ≤ L.width
  right : L.width ≤ C*s
  prod_length : L.product.length ≤ C*s
  prod_error : ∀ x y, ‖Seed.diagonal s L.product x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s
  allocated : s+L.work+L.scratch ≤ C*s
  fourier_length : L.fourier.length ≤ C*s
  overlap : 9/10 ≤ ‖Twirl.overlap (Fourier.core L.fourier)‖

def side (C p : ℕ) := subword (Seed.exponent C) p

theorem lists_exist :
    ∃ C N : ℕ, ∀ {p : ℕ}, N ≤ p →
      16*divisor (Seed.exponent C) ≤ p+1 ∧ ∃ L : Lists (side C p), L.Valid C := by
  obtain ⟨N,c,hc⟩ := Fourier.available
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  let C := max (2+2*g) c
  let D := divisor (Seed.exponent C)
  refine ⟨C,16*D + 2*D*N,?_⟩
  intro p hp
  have hh : 16*D ≤ p+1 := by omega
  have hs : 1 ≤ side C p := by have := subword_min (C:=Seed.exponent C) hh; exact le_trans (by decide : 1 ≤ 16) this
  have hn : N ≤ side C p := by
    have := (subword_bounds (C:=Seed.exponent C) (show 2*D ≤ p+1 by omega)).2.2
    exact (Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans
      (hp.trans (Nat.le_succ p |>.trans this.le))) (by have := divisor_pos (Seed.exponent C); unfold D; omega))
  obtain ⟨w,a,hw,r,hr,ho⟩ := hc (side C p) ⟨_,rfl⟩ hn
  obtain ⟨n,h₀,h₁,t,h₂,ht⟩ := Seed.physical hg hs
  have hL := Nat.mul_le_mul_right (side C p) (le_max_left (2+2*g) c)
  have hR := Nat.mul_le_mul_right (side C p) (le_max_right (2+2*g) c)
  exact ⟨hh,⟨n,w,a,t,r⟩,h₀,h₁.trans hL,h₂.trans hL,ht,hw.trans hR,hr.trans hR,ho⟩

def tables (C j p : ℕ) (L : Lists (side C p)) :
    Run.Charged (Local (side C p) × Fourier.Plan (side C p)) :=
  let u := localMean C p j L.product
  let v := Fourier.runPlan L.fourier (Fourier.resolution p)
  ⟨(u.out,v.out),u.cost+v.cost⟩

open Shifts

structure Correct (C j p : ℕ) (L : Lists (side C p)) : Prop where
  packed : 2 ∣ side C p ∧ side C p ∣ Dyadic.wordWidth p ∧
    Dyadic.wordWidth p ≤ 1024*divisor (Seed.exponent C)*side C p
  local_block :
    let u := (tables C j p L).out.1
    u.Valid (2*Dyadic.wordWidth p) (multiplier C j * side C p) ((rate C j+2)*(p+1))
  mean :
    let u := (tables C j p L).out.1
    Ready p (rate C j+2) u.coeff u.scale
  selector : (tables C j p L).out.2.cuts.Valid (Fourier.resolution p)
  forward :
    let v := (tables C j p L).out.2
    Ready p (3*(C+4100)) v.poly v.exp
  backward :
    let v := (tables C j p L).out.2
    Ready p (3*(C+4100)) (reflect v.poly) v.exp
  unit :
    let v := (tables C j p L).out.2
    ‖eval v.poly v.exp‖ ≤ 1
  transforms :
    let v := (tables C j p L).out.2
    ∀ {l g : ℕ} {δ : ℝ}, ApproxBlock (productLayer (side C p) l) g δ →
      ApproxBlock ((eval v.poly v.exp)^l • copies l (qft (side C p)))
        (amplifiedCost (side C p) l (L.fourier.length+L.scratch+L.work) g (Fourier.resolution p))
        (6*δ)

theorem table_generation (C : ℕ) :
    ∃ j K : ℕ, ∀ {p : ℕ}, 16*divisor (Seed.exponent C) ≤ p+1 →
      ∀ L : Lists (side C p), L.Valid C →
      (tables C j p L).cost ≤ K*2^p ∧ Correct C j p L := by
  obtain ⟨j,k,hk⟩ := from_seed C
  obtain ⟨v,hv⟩ := Fourier.plan_budget C
  refine ⟨j,k+v,?_⟩
  intro p hp L h
  have h₀ : 2*divisor (Seed.exponent C) ≤ p+1 := by omega
  have h₁ := subword_packing h₀
  have h₂ := (simulation_exponents h₀).2
  obtain ⟨ht,hu⟩ := hk L.product hp h.left h.right h.prod_length h.prod_error
  have hb := hv h₀ h.allocated L.fourier h.fourier_length
  obtain ⟨hc,ha,hr,hf⟩ := Fourier.complete (p:=p) L.fourier
    ((by decide : 3 ≤ 16).trans (subword_min hp)) h₁.1 h₂ h.fourier_length h.overlap
  rw [add_mul]
  exact ⟨Nat.add_le_add ht hb,h₁,hu,hu.ready h₂,hc,ha,ha.conjugate,hr,hf⟩

theorem joint :
    ∃ C N j K : ℕ, ∀ {p : ℕ}, N ≤ p →
      ∃ L : Lists (side C p), L.Valid C ∧
      (tables C j p L).cost ≤ K*2^p ∧ Correct C j p L := by
  obtain ⟨C,N,h⟩ := lists_exist
  obtain ⟨j,K,hK⟩ := table_generation C
  refine ⟨C,N,j,K,?_⟩
  intro p hp
  obtain ⟨hh,L,hL⟩ := h hp
  exact ⟨L,hL,hK hh L hL⟩

end UnitaryQFT.Preprocessing.Calibration
