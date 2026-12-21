import UnitaryQFT.Calibration.Storage

/-! From the gate list for Appendix I to the three cutoffs and the
coefficient vector for the scalar in Appendix E. -/
namespace UnitaryQFT.Preprocessing.Calibration.Fourier
open LinearQFT LinearQFT.Circuit Exact Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {s n w a d g C p : ℕ}
open Twirl Small

structure Plan (s : ℕ) where
  cuts : Cuts
  poly : Poly s
  exp : ℕ

def runPlan (gs : List (Gate (s+w+a))) (m : ℕ) : Run.Charged (Plan s) :=
  let v := coefficients gs
  let d := exponent s gs.length
  let t := guard s m
  let u := select v.out d t m
  let r := build (registers (unitWidth s d t m)) v.out d u.out m
  ⟨⟨u.out,r.out,den s gs.length m⟩,v.cost+u.cost+r.cost⟩

theorem plan_eq (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) {m : ℕ}
    (hm : 4 ≤ m) (hl : 9/10 ≤ ‖overlap (core gs)‖) :
    (runPlan gs m).out =
      ⟨choose gs m,output gs (choose gs m) m,den s gs.length m⟩ := by
  let b := (evaluate (coefficients gs).out (guard s m)).val
    (shift s (guard s m) (exponent s gs.length))
  have hz : b ≠ 0 := by
    intro hz
    have hh := approximation gs hs he m
    change ‖b - _‖ ≤ _ at hh
    rw [hz,zero_sub,norm_neg] at hh
    linarith [Cuts.enough hm]
  have hv := (choose_correct gs hs he hm hl).1
  simp only [runPlan,select_eq _ _ _ _ hz hv,build_out]
  rfl

theorem bound (gs : List (Gate (s+w+a))) (m : ℕ) :
    let L := unitWidth s (exponent s gs.length) (guard s m) m
    (runPlan gs m).cost ≤ (coefficients gs).cost + 23000000*(2^s)^3*L^4 := by
  intro L
  have hh : 1 ≤ L := by unfold L unitWidth; omega
  have hb : 1 ≤ registers L := by unfold registers; omega
  simp only [runPlan,add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add (select_cost ..) (build_cost _ _ _ _ hb)).trans ?_
  have hw : registers L ≤ 12*L := by unfold registers; omega
  have ht := Nat.pow_le_pow_right (show 1 ≤ 2^s from Nat.one_le_pow _ _ (by decide)) (by decide : 2 ≤ 3)
  have he := Nat.pow_le_pow_right hh (by decide : 2 ≤ 4)
  have hu : 10240*(2^s)^2*(registers L)^2 ≤ 2000000*(2^s)^3*L^4 := by
    calc
      _ ≤ 10240*(2^s)^3*(12*L)^2 := by gcongr
      _ = 1474560*(2^s)^3*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) he
  refine (Nat.add_le_add_left hu _).trans_eq ?_
  unfold L
  ring

def resolution (p : ℕ) := 8*Dyadic.wordWidth p

theorem resolution_bound (p : ℕ) :
    128*p+7 ≤ resolution p ∧ resolution p ≤ 4096*(p+1) := by
  obtain ⟨h₁,h₂⟩ := Dyadic.word_range p
  unfold resolution
  rw [←pow_succ',Nat.clog_pow _ _ (by decide)] at h₁
  omega

theorem units {d : ℕ} (hs : s ≤ p+1) (hd : d ≤ C*s) :
    unitWidth s (exponent s d) (guard s (resolution p)) (resolution p)
      ≤ (C+13000)*(p+1) := by
  have := (resolution_bound p).2
  have hh := hd.trans (Nat.mul_le_mul_left _ hs)
  rw [add_mul]
  unfold unitWidth exponent guard Root.bits
  omega

theorem plan_budget (C : ℕ) :
    ∃ K : ℕ, ∀ {p w a : ℕ},
      let s := subword (Seed.exponent C) p
      2*divisor (Seed.exponent C) ≤ p+1 → s+w+a ≤ C*s →
      ∀ gs : List (Gate (s+w+a)), gs.length ≤ C*s →
      (runPlan gs (resolution p)).cost ≤ K*2^p := by
  obtain ⟨k,hk⟩ := budget C
  obtain ⟨j,hj⟩ := table_updates (Seed.exponent C) 4
  refine ⟨k+23000000*(C+13000)^4*j,?_⟩
  intro p w a s hp hw gs hg
  have hs : s ≤ p+1 := (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans (subword_bounds hp).2.1
  rw [add_mul k]
  refine (bound gs _).trans (Nat.add_le_add (hk hp hw gs hg) ?_)
  calc
    _ ≤ 23000000*(2^s)^3*((C+13000)*(p+1))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (units hs hg) _)
    _ = 23000000*(C+13000)^4*(tableSide (Seed.exponent C) p ^ 3*(p+1)^4) := by
      unfold tableSide s
      ring
    _ ≤ _ := by rw [mul_assoc _ j]; exact Nat.mul_le_mul_left _ (hj p hp)

end UnitaryQFT.Preprocessing.Calibration.Fourier
