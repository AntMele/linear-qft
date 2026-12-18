import LinearQFT.Paper.Factory
import LinearQFT.Quantum.Density

/-! Lemmas IV.4 and IV.5 with both quantum and classical costs, using the same tables as the modular decoder. -/

noncomputable section
namespace LinearQFT
open Factory Circuit Decoder DecodeRAM Resource Matrix

variable {A : Family} (E : Explicit A)

def DecodesBatch {h : ℕ} (C : Code h) (a : Mem) (p : ℕ) : Prop :=
  (∀ o : Checks p h, compute a C.d C.D o = estimate C o) ∧
  batchTime (4*h) h p C.d C.D a ≤ decodeFactor C.d C.D * (4*h*p) * bits (4*h*p+2)

theorem decodes_batch (t p : ℕ) (hp : 0 < p) :
    DecodesBatch (A.code (A.pick t)) (E.tables t) p :=
  ⟨(batch_agrees E t p).2,
    batch_time _ (E.tables_correct t) (Nat.zero_lt_of_lt (A.size_gt _)) hp⟩

theorem ideal_checks (t p : ℕ) (hp : 0 < p) :
    let i := A.pick t
    let h := A.size i
    let m := 4*h
    let C := A.code i
    let F := correcting C p
    F.TP ∧
    (∀ x : Batch p m, correctable C x →
      F.act (pureState (ready x h)) = pureState (clean p m)) ∧
    Program (max 3 (p+1)) F ((172*A.d+62)*m*p) (m*(2*p)+2*(h*(2*p))+p+1) 0 ∧
    DecodesBatch C (E.tables t) p := by
  let C := A.code (A.pick t)
  have hc := correcting_cost (le_max_left 3 (p+1)) (Nat.le_succ p |>.trans
    (le_max_right 3 (p+1))) C
  exact ⟨correcting_tp C p,ideal_correction C,hc.mono (fix_bound hp _ _) le_rfl le_rfl,
    decodes_batch E t p hp⟩

theorem one_round (t p w : ℕ) (hp : 0 < p) (hw : alpha w ≤ A.tau/4) :
    let i := A.pick t
    let h := A.size i
    let m := 4*h
    let C := A.code i
    let F := Factory.round C p w
    let κ := rate A.tau w
    0 < κ ∧ F.TP ∧
    (∀ (R : Type) [Fintype R] [DecidableEq R]
        (ρ : Sq (Checks p h × R)) (σ : Sq R) (d : ℝ),
      Density σ → TraceLE (ρ - tensor (pureState (seeds p h)) σ) d →
      TraceLE ((F.withRef R).act ρ - tensor (pureState (clean p m)) σ)
        (d + 4*p*Real.exp (-(m*κ)))) ∧
    Program (max 3 (p+1)) F (roundFactor w A.d*m*p) (3*m*p+p+1) (m*(2*p)) ∧
    DecodesBatch C (E.tables t) p := by
  let C := A.code (A.pick t)
  exact ⟨rate_pos A.tau_pos A.tau_lt hw,round_tp C p w,
    fun _ _ _ _ _ _ hs hρ => round_error C hw hs.norm hρ,
    round_program (le_max_left 3 (p+1)) (le_max_right 3 (p+1)) hp C w,
    decodes_batch E t p hp⟩

end LinearQFT
