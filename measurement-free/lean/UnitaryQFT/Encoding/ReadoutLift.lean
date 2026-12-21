import UnitaryQFT.Encoding.ReadoutCode
import UnitaryQFT.Synthesis.ScanHit

/-! The same integer matrix serves as both the encoder in the common
decoding event and the word encoder in the coherent readout circuit. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT Matrix Subword Encoding Voting Seed Lift

variable {k q t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem words_eq (G : Matrix I (Fin k) ℤ) (x : Fin k → Word q) :
    Seed.words G x = applyWords G x := by
  funext i
  simp [Seed.words,mulVec,dotProduct,applyWords]

/-- Every arithmetic network implementing the encoder also provides rows
whose evaluation agrees with that network at all word widths. -/
theorem lift_rows (C : Code k (Fin k) I) (G : Matrix I (Fin k) ℤ) {c : ℕ}
    (hn : Batch.Network G c) (hb : Binary G C.enc) :
    ∃ R : I → Row k, (∀ q, Represents G R q) ∧
      encodeRows R = fun x => indicator (C.enc (support x)) := by
  obtain ⟨R,he,hr⟩ := rows_of_network hn
  exact ⟨R,fun _ x i => by rw [hr,words_eq],he.trans hb.bits⟩

/-- The gate count for the decoder is conditional only on the cost of
a single group decoder. The encoder cost and error event are unconditional. -/
theorem lifted_of_checks {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    (H : Checks k J Y) (hH : SparseChecks H) {l : ℕ}
    (hj : 0 < Fintype.card J) (hr : 256 * Fintype.card Y = 81 * Fintype.card J)
    (hk : 2 ≤ k) (hl : k ≤ 2^l) (hb : 2*Fintype.card J*(2*l+1)^2 ≤ k) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : Matrix I (Fin k) ℤ)
        (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k),
      Fintype.card I ≤ 4*k ∧ Batch.Both G (336*k) ∧ (∀ q, Represents G R q) ∧
      Common R D ∧ Computes (encodeRows R) (1620*k) ∧
      (∃ a : Fin k ↪ I, ∀ x i, encodeRows R x (a i) = x i) ∧
      ∀ b : ℕ, H.cost b → Computes D ((4*b+10000)*k) := by
  obtain ⟨I,fi,di,hs,C,G,hG,hB,hE,hD⟩ := recursive_lift H hH hj hr
    (by omega) hl hb k (Fin k) (Fintype.card_fin _)
  have hi : Fintype.card I ≤ 4*k := by omega
  obtain ⟨enc,D,rfl,rfl,ha,_,hf⟩ := C.common hk hi
  obtain ⟨R,hr',he⟩ := lift_rows C G hG.1 hB
  refine ⟨I,fi,di,G,R,(fun y => indicator (C.dec (support y))),hi,hG.mono (by omega),hr',?_,?_,⟨C.data,?_⟩,?_⟩
  · unfold Common
    rw [he]
    exact hf
  · rw [he]
    exact hE.mono (by omega)
  · rw [he]
    exact ha
  · intro b hc
    apply (hD b hc).mono
    rw [add_mul,mul_comm 4,mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left b hi) _

theorem lifted_code (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : Matrix I (Fin k) ℤ)
        (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k),
      Fintype.card I ≤ 4*k ∧ Batch.Both G (336*k) ∧ (∀ q, Represents G R q) ∧
      Common R D := by
  obtain ⟨t,l,ht',hkt,hl,hb⟩ := sizes hk ht
  obtain ⟨J,Y,fj,dj,fy,dy,hj,hr,H,hH⟩ := sparse_checks ht' (by omega : 0 < k) hkt
  rw [← hj] at hb
  obtain ⟨I,fi,di,G,R,D,hi,hg,hr',hc,_⟩ :=
    lifted_of_checks H hH (by rw [hj]; positivity) hr hk hl hb
  exact ⟨I,fi,di,G,R,D,hi,hg,hr',hc⟩

end UnitaryQFT.Readout
