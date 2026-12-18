import LinearQFT.Compiler.Fuse

/-! An injection or a refill uses one unit of fuel, on every history. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

variable {T : Bank} {s : S.Profile} {v w : Ket B} {U : Sq A}
  {H : Process (A × B) (A × B)} {u : H.Outcome → ℕ} {t : ℕ}

def Trial (S : Bank) (U : Sq A) (s : S.Profile) (t : ℕ) :=
  ∃ b : Refinement S (Process.single U), Valid b s t 0 1

theorem Access.spend (z : Access S T B s v w) (h : Weighted T H g u)
    (hg : g ≤ stepPrice) (d : H.Outcome → ℂ)
    (hn : ∀ i, H.K i * appendKet A v = d i • (appendKet A w * U))
    (hs : ∑ i, ‖d i‖^2 = 1)
    (hl : z.multiplier * (∑ i, ‖d i‖^2 * ((4:ℝ)^(u i) * T.value z.base t)) ≤
      4 * S.value s (t+1)) :
    Trial S U s (t+1) := by
  obtain ⟨a,ha,hm⟩ := h z.base t
  let b : Refinement S (Process.single U) :=
    { J := fun _ => a.process.Outcome
      op := fun _ j => (a.op j.1 j.2).submatrix (group A z.e) (group A z.e)
      coeff := fun _ j => d j.1 * a.coeff j.1 j.2
      next := fun _ j => z.finish (a.next j.1 j.2)
      left := fun _ j => a.left j.1 j.2 }
  let e : b.process.Outcome ≃ a.process.Outcome :=
    (Equiv.sigmaEquivProd Unit a.process.Outcome).trans (Equiv.uniqueProd _ _)
  have he := group_wire A z.wires
  refine ⟨b,?_,fun _ j => (ha.budget j.1 j.2).trans (Nat.le_succ t),?_,?_⟩
  · refine ((ha.physical.view he he).rename (G := b.process) e (fun _ => rfl)).mono ?_
    rintro ⟨_,i,j⟩
    change g+stepPrice*(t-a.left i j) ≤ 0+stepPrice*(t+1-a.left i j)
    have := ha.budget i j
    unfold stepPrice at *
    omega
  · rintro _ ⟨i,j⟩ hj
    change d i * a.coeff i j ≠ 0 at hj
    exact fuse z.e z.before (z.after (a.next i j)) (ha.exact i j (right_ne_zero_of_mul hj)) (hn i)
  · intro l
    have hh := Moment.average (J := a.J) (u := fun i => ‖d i‖^2)
      (w := a.mass) (v := a.value) (fun _ => sq_nonneg _) hs hm z.ge hl
    unfold Refinement.mass Refinement.value at *
    simpa only [b,norm_mul,mul_pow,z.account,pow_one] using hh

theorem stop (U : Sq A) (S : Bank) (s : S.Profile) : Trial S U s 0 := by
  let b : Refinement S (Process.single U) :=
    { J := fun _ => Unit
      op := fun _ _ => 1
      coeff := fun _ _ => 0
      next := fun _ _ => s
      left := fun _ _ => 0 }
  refine ⟨b,?_,fun _ _ => le_rfl,fun _ _ h => False.elim (h rfl),?_⟩
  · exact (Runtime.coherent (A := A × S.W) Discrete.skip).rename (G := b.process)
      (Equiv.sigmaUnique Unit (fun _ => Unit)) (fun _ => rfl)
  · intro i
    unfold Refinement.mass Refinement.value
    simp only [b,norm_zero,zero_pow (by decide : 2 ≠ 0),pow_one]
    exact (Moment.missing _).mono (one_le_mul_of_one_le_of_one_le (by norm_num)
      (credit_start (S.empty s)))

end LinearQFT.Compiler
