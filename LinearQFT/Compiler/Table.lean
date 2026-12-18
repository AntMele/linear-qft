import LinearQFT.Compiler.Compare

/-! A four-entry phase table for the two data amplitudes and the real and imaginary parts. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Sign
variable {w : ℕ}

def matchOne (a x : Bool) : Bool := decide (x = a)

theorem match_cost (a : Bool) : Reversible 3 (matchOne a) 1 0 := by
  cases a
  · exact Reversible.x.change (by intro x; cases x <;> decide)
  · exact (Reversible.skip.mono (by decide : 0 ≤ 1) le_rfl).change (by intro x; cases x <;> decide)

def matchPair (a x : Cell) := (matchOne a.1 x.1,matchOne a.2 x.2)

theorem match_pair (a : Cell) : Reversible 3 (matchPair a) 2 0 :=
  ((match_cost a.1).left Bool).seq ((match_cost a.2).right Bool)

def flip (m : ℕ) (j : Word w) : ℂ := if j.val < m then 1 else -1

def mask (a : Cell) (m : ℕ) (u : Cell × Word w) : ℂ :=
  if u.1 = a then flip m u.2 else 1

def cost (w : ℕ) := 2*(45*(1+w)+1)+22

theorem mask_phase (a : Cell) (m : ℕ) (hm : m ≤ 2^w) :
    Phase 3 (mask (w := w) a m) (cost w) (w+3) := by
  have hc := (controlled_twice (1 : Word 1) le_rfl).through ((match_pair a).left Bool)
  have he := ((hc.left (Word w)).view (Wiring.swapLast _ _ _)).through
    (((add_cost w m).right Cell).view (Wiring.assoc _ _ _))
  apply ((clean he).mono (by unfold cost; rw [width_bool]; omega)
    (by rw [width_bool]; omega)).change
  rintro ⟨⟨x,b⟩,j⟩
  change triple (1 : Word 1) (matchOne a.1 x) (matchOne a.2 b)
    (add m (j,zeros Bool)).2 = mask a m ((x,b),j)
  rw [zeros_bool,add_bit m hm]
  simp only [triple,minus_one,matchOne,mask,flip,Bool.and_eq_true,decide_eq_true_eq]
  rcases a with ⟨u,v⟩
  by_cases hx : x = u <;> by_cases hy : b = v <;> by_cases hz : j.val < m <;>
    simp [hx,hy,hz,le_of_not_gt,not_le]

theorem quarter : χ (1 : Word 2) = Complex.I := by
  have h := χ_nat 2 1
  norm_num [turn,show 2 * Real.pi * (1/(2:ℝ)^2) = Real.pi/2 by ring] at h
  rw [h,show 2 * Real.pi * (1/(4:ℝ)) = Real.pi/2 by ring,LinearQFT.phase,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

def mark (m : Cell → ℕ) (x : Bool × Bool × Word w) :=
  (if x.2.1 then Complex.I else 1) * flip (m (x.1,x.2.1)) x.2.2

theorem table_phase (m : Cell → ℕ) (hm : ∀ a, m a ≤ 2^w) :
    Phase 3 (mark (w := w) m) (1+4*cost w) (w+3) := by
  have h := Phase.prod univ (fun a => mask a (m a)) (fun a _ => mask_phase _ _ (hm a))
  have hi := ((Phase.single (1 : Word 2) (by decide : 2 ≤ 3)).left (Word w)).right Bool
  have hp := hi.mul (h.view (Wiring.assoc _ _ _).symm)
  have he : Fintype.card Cell = 4 := by decide
  apply (hp.mono (by rw [card_univ,he]) (by omega)).change
  rintro ⟨x,b,j⟩
  change (if b then χ (1 : Word 2) else 1) * (∏ a, mask a (m a) ((x,b),j)) = _
  simp [mask,quarter,mark]

end Sign

end LinearQFT.Compiler
