import UnitaryQFT.Inner.Normalize

/-! Evaluate the same circuit on the all-zero input in reverse. The product has a real multiplier and doubles the error bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n s b g k d : ℕ}
    {u : Circuit A} {U : Sq A}


def balanced (e : Pos A ≃ Fin n) (u : Circuit A) :=
  seq u (hide e (right (adj u) A))

omit [Fintype A] [DecidableEq A] in
theorem balanced_size (e : Pos A ≃ Fin n) (hu : Size u g) :
    Size (balanced e u) (g+(7*g+n)) :=
  hu.seq ((hu.adj.right A).hide e)

theorem balanced_has (e : Pos A ≃ Fin n) {f : A → ℂ} (hu : Has u (diagonal f)) :
    Has (balanced e u) (diagonal fun x => f x * conj (f (zeros A))) := by
  have ht := hu.adj
  rw [diagonal_conjTranspose] at ht
  have hh := hu.seq ((ht.rightD A).hide e)
  convert hh using 1
  ext i j
  by_cases he : i = j <;> simp [Matrix.mul_diagonal,he,Pi.star_apply,mul_comm]

theorem balanced_approx {f : A → ℂ} {a : ℝ} {z : ℂ}
    (hu : Approx u (fun x => z*f x) a) (e : Pos A ≃ Fin n) (h : f (zeros A) = 1)
    (hz : ‖z‖ ≤ 1) :
    Approx (balanced e u) (fun x => z*conj z * f x) (a+a) := by
  obtain ⟨v,hv,he⟩ := hu
  refine ⟨_,balanced_has e hv,fun x => ?_⟩
  have hx : ‖v x‖ ≤ 1 := by simpa using entry_small hv e x x
  have hr := he (zeros A)
  dsimp only at hr ⊢
  rw [h,mul_one] at hr
  rw [mul_right_comm z]
  exact close_prod hx (by rwa [RCLike.norm_conj]) (he x) (close_conj hr)

def correct (e : Pos A ≃ Fin n) (u : Circuit A) (s k : ℕ) :=
  normalize e (balanced e u) s k

omit [Fintype A] [DecidableEq A] in
theorem correct_size (e : Pos A ≃ Fin n) (hu : Size u g) (s k : ℕ) :
    Size (correct e u s k) (500000*(g+n+s+1)) :=
  (normalize_size e (balanced_size e hu) s k).mono (by omega)

theorem correct_has {f : A → ℂ} {a : ℝ} {z : ℂ}
    (hu : Approx u (fun x => z*f x) a) (e : Pos A ≃ Fin n) (h : f (zeros A) = 1)
    (hf : ∀ x, ‖f x‖ = 1) (hl : 18/25 ≤ ‖z‖) (hz : ‖z‖ ≤ 1) (s : ℕ) :
    ∃ k < 2^s, Approx (correct e u s k) f (15*((a+a)+2/(2:ℝ)^s)) := by
  obtain ⟨k,hk,hv,he⟩ := real_choice hl hz s
  exact ⟨_,hk,normalize_has hf (balanced_approx hu e h hz) e hk hv
    (by rw [norm_mul,RCLike.norm_conj]; nlinarith [norm_nonneg z]) he⟩

variable {B : Type} [Reg B] [Fintype B] [DecidableEq B]

theorem Approx.project {a : ℝ} {v : A → ℂ} (h : Approx u v a)
    (e : Pos A ≃ Fin n) {w : Read B A} {f : B → A} (hw : Reads w f) :
    Approx (pullList e w u) (v ∘ f) a := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨_,pullList_diag hq e hw,fun x => he _⟩

omit [Reg B] [Fintype B] [DecidableEq B] in
theorem Approx.mul {a b : ℝ} {v t : A → ℂ} {w : Circuit A} (h : Approx u v a)
    (q : Approx w t b) (e : Pos A ≃ Fin n) (hv : ∀ x, ‖v x‖ ≤ 1) :
    Approx (seq u w) (fun x => v x * t x) (a+b) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨r,hr,hz⟩ := q
  have hh := hf.seq hr
  rw [diagonal_mul_diagonal] at hh
  refine ⟨_,hh,fun x => ?_⟩
  dsimp only
  rw [mul_comm (v x),add_comm a]
  exact close_prod (by simpa using entry_small hr e x x) (hv x) (hz x) (he x)

end Inner

end UnitaryQFT.Preprocessing.Wired
