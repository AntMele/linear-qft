import LinearQFT.Compiler.Initialize
import LinearQFT.Compiler.Reduction

/-! A finite compilation theorem for a fully adaptive dyadic circuit. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

def fuel (q w : ℕ) := 16*(q+w)

theorem exhaust {I : Type} (C : Phases I) [Fintype I] [DecidableEq I] (q w : ℕ) :
    4^q * C.pack.value (Phases.full I) (fuel q w) ≤ 1/(2:ℝ)^w := by
  rw [Bank.value,credit,C.full_empty,pow_zero,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,fuel,pow_mul,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

def slots (P u : ℕ) := P * 2^u

def price (g r P u k w : ℕ) :=
  slots P u * (2*singlePrice w) + (9*g+3*r) + stepPrice*fuel (k*g) w + slots P u*2

def noise (P u w : ℕ) := (36*(slots P u:ℝ)+2)/(2:ℝ)^w

theorem compile {s P u w : ℕ} (h : Program P F g s r)
    (hk : P ≤ k*u) (hw : 3 ≤ w) :
    Compiled F (price g r P u k w) (noise P u w) := by
  let C := grid P u
  obtain ⟨a,ha⟩ := Rotations.program (all_rotations _ _ _ hk) h (Phases.full (Keys P u)) (fuel (k*g) w)
  have hc := ha.compile h.tp ((Phases.prepare hw C).cost A)
  have he : Fintype.card (Keys P u) = slots P u := by simp [Keys,slots]
  have hs : width (grid P u).pack.W = slots P u*2 := (Phases.width_pack _).trans (by rw [he])
  rw [hs,he] at hc
  apply hc.mono le_rfl
  calc
    _ ≤ (slots P u:ℝ)*(36/2^w)+2*(1/2^w) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (exhaust _ _ _) (by norm_num))
    _ = _ := by unfold noise; ring

end LinearQFT.Compiler
