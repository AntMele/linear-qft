import UnitaryQFT.Decoder.VoteCircuit
import UnitaryQFT.Encoding.ReadoutLift

/-! The decoder and the lifted network must refer to the same code.
Here the same incidence matrix supplies the first round in both proofs. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT Matrix Subword Encoding Voting Seed Lift Finset
open scoped Classical

variable {k t : ℕ}

theorem network_checks (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      ∃ H : Checks k I R, SparseChecks H ∧ H.cost (2700000+10000*t) := by
  letI : Fintype Decoder.ColorField := Fintype.ofFinite _
  obtain ⟨P,m,⟨D⟩,sep,hb⟩ := concrete t
  let R := Location × P.Rows
  refine ⟨Position t,R,_,_,_,_,
    position_count _,?_,P.directChecks D sep hk hkt,?_,P.run_cost hb⟩
  · have hc : Fintype.card Location = 9 := by simp [Location]
    rw [Fintype.card_prod,hc]
    exact P.row_count (hb 1 ht)
  · refine ⟨?_,checks P,checks_binary P,?_,check_wires P (hb 1 ht)⟩
    · unfold indicator
      simp only [Partitions.directChecks,Partitions.sideChecks,places,
        mem_filter,mem_univ,true_and]
      exact P.compute_compact (hb 1 ht)
    · convert check_binary_map P using 1


theorem concrete_code (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : Matrix I (Fin k) ℤ)
        (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k),
      Fintype.card I ≤ 4*k ∧ Batch.Both G (336*k) ∧ (∀ q, Represents G R q) ∧
      Common R D ∧ Computes D (decodingBudget k) := by
  let l := Nat.clog 2 k
  let t := Nat.clog 2 l
  have hl : 2 ≤ l := by
    by_contra! h
    have : t = 0 := Nat.clog_of_right_le_one (by omega) _
    change 20 ≤ t at ht
    omega
  have ha : k ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hb : l ≤ 2^t := Nat.le_pow_clog (by decide) _
  have h₁ : 2^(t-1) < l := Nat.pow_pred_clog_lt_self (by decide) hl
  have h₂ : 2^(l-1) < k := Nat.pow_pred_clog_lt_self (by decide) hk
  change 20 ≤ t at ht
  obtain ⟨J,R,fj,dj,fr,dr,hj,hr,H,hH,hD⟩ :=
    network_checks (t:=t) (by omega) (by omega : 0 < k)
      (ha.trans (Nat.pow_le_pow_right (by decide) hb))
  have hs := terminal_size ht hb
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans h₂.le) hj.le
  obtain ⟨I,fi,di,G,R',D,hi,hg,hr',hc,_,_,hd⟩ :=
    lifted_of_checks H hH (by rw [hj]; positivity) hr hk ha hs
  refine ⟨I,fi,di,G,R',D,hi,hg,hr',hc,?_⟩
  apply (hd _ hD).mono
  unfold decodingBudget
  change _ ≤ (10810000 + 40000 * t) * k
  exact Nat.mul_le_mul_right _ (by omega)

end UnitaryQFT.Readout
