import UnitaryQFT.Synthesis.ReadoutNetwork
import UnitaryQFT.Synthesis.ReadoutCost

/-! Isolating the work at different voting scales. All other operations
in the protected code have linear cost. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT Matrix Subword Encoding Voting Seed Lift Dyadic

def Code (k b : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : Matrix I (Fin k) ℤ)
      (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k),
    Fintype.card I ≤ 4*k ∧ Batch.Both G (336*k) ∧ (∀ q, Represents G R q) ∧
    Common R D ∧ Computes D b

/-- Cost per position for a single group, with no promise on the
syndromes or the incoming data. -/
def GroupCost (k t b : ℕ) :=
  ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
    Fintype.card I = 2^(128*(t*(t+1))) ∧
    256 * Fintype.card R = 81 * Fintype.card I ∧
    ∃ H : Checks k I R, SparseChecks H ∧ H.cost b

def LinearGroups (b : ℕ) :=
  ∀ k t : ℕ, 1 ≤ t → 0 < k → k ≤ 2^(2^t) → GroupCost k t b

variable {b k p : ℕ}

theorem groups_code (h : LinearGroups b) (hk : 2 ≤ k)
    (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) : Code k ((4*b+10000)*k) := by
  obtain ⟨t,l,ht',hkt,hl,hb⟩ := sizes hk ht
  obtain ⟨J,Y,fj,dj,fy,dy,hj,hr,H,hH,hd⟩ := h k t ht' (by omega) hkt
  rw [← hj] at hb
  obtain ⟨I,fi,di,G,R,D,hi,hg,hr',hc,_,_,hD⟩ :=
    lifted_of_checks H hH (by rw [hj]; positivity) hr hk hl hb
  exact ⟨I,fi,di,G,R,D,hi,hg,hr',hc,hD b hd⟩

/-- A threshold for which the explicit family of codes is available. -/
def threshold : ℕ := 2^(2^20)

theorem large_code (hp : threshold ≤ p) :
    256 ≤ p ∧ 2 ≤ pairIndex p+1 ∧ 20 ≤ Nat.clog 2 (Nat.clog 2 (pairIndex p+1)) := by
  have hn : 256 ≤ p := by
    refine le_trans ?_ hp
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by decide : 8 ≤ 2^20)
  have hk := many_pairs hn
  refine ⟨hn,by omega,?_⟩
  have h := Nat.clog_mono_right 2 (Nat.clog_mono_right 2 (hp.trans hk))
  rw [threshold,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)] at h
  exact h

end UnitaryQFT.Readout
