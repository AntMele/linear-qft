import UnitaryQFT.Shifts.SeedScan

/-!
The mask uses the common failure estimate for a systematic code.
We allow any decoder with this guarantee. The distance construction
below is one example. The voting construction also bounds the gate cost.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset Matrix Batch

variable {k C p w : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- Every fact assumed about an encoder is proved in family_exists below. -/
structure Family (k C : ℕ) (R : Type) [Fintype R] where
  check : Matrix R (Fin k) ℤ
  rows : Fin k ⊕ R → Row k
  positive : 0 < k
  size : Fintype.card R ≤ C*k
  cost : Both check (C*k)
  binary : encodeRows rows = encode (full check)
  lift : ∀ p : ℕ, ∀ t : Fin k → Word p, ∀ i, (rows i).lift t = words (full check) t i
  recover : (Fin k ⊕ R → Bool) → Bits k
  guarantee : ∀ [DecidableEq R] (P : Fin k ⊕ R → Law Bool),
    (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure (encode (full check)) recover) ≤ 1/(k:ℝ)^5

theorem family_exists :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k →
      ∃ (R : Type) (_ : Fintype R), Nonempty (Family k C R) := by
  obtain ⟨C,h⟩ := systematic_family
  refine ⟨C, fun k hk => ?_⟩
  obtain ⟨R,iR,A,hs,hc,hd⟩ := h k hk
  obtain ⟨rows,he,hl⟩ := rows_of_network ((both_one (I := Fin k)).pair hc).1
  refine ⟨R,iR,⟨A,rows,hk,hs,hc,he,hl,decoder (encode (full A)),?_⟩⟩
  intro _ P hp
  exact common_event hk _ hd P hp

namespace Family

variable (F : Family k C R)

def decode := F.recover

theorem common (P : Fin k ⊕ R → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (commonFailure (encode (full F.check)) F.decode) ≤ 1/(k:ℝ)^5 :=
  F.guarantee P hp

theorem failure (hw : 28 ≤ w) (t : Fin k → Word p) :
    (independent (fun i => estimateLaw (show 0 < w by omega) ((F.rows i).lift t))).prob
      (fun e => scan F.rows F.decode (received F.rows t e) p ≠ t) ≤ (p:ℝ) / (k:ℝ)^5 :=
  scan_failure hw t _ _ (by rw [F.binary]; exact F.common)

/-- The mask decoder is evaluated at the all-zero data string. -/
def syndrome (e : Fin k ⊕ R → Bool) : R → Bool :=
  fun i => encode F.check (fun j => e (.inl j)) i ^^ e (.inr i)

def candidate (s : R → Bool) : Fin k ⊕ R → Bool :=
  let x := F.decode (Sum.elim (fun _ => false) s)
  Sum.elim x (fun i => encode F.check x i ^^ s i)

omit [DecidableEq R] in
theorem syndrome_candidate (s : R → Bool) : F.syndrome (F.candidate s) = s := by
  funext i
  simp [syndrome, candidate]

omit [DecidableEq R] in
theorem candidate_eq (e : Fin k ⊕ R → Bool)
    (hg : ¬ commonFailure (encode (full F.check)) F.decode e) :
    F.candidate (F.syndrome e) = e := by
  let x : Bits k := fun j => e (.inl j)
  have he : Sum.elim (fun _ : Fin k => false) (F.syndrome e) =
      fun i => encode (full F.check) x i ^^ e i := by
    funext i
    cases i with
    | inl i => simp [full_data,x]
    | inr i => rfl
  have hx : F.decode (Sum.elim (fun _ => false) (F.syndrome e)) = x := by
    rw [he]
    exact of_not_not fun h => hg ⟨x,h⟩
  unfold candidate
  rw [hx]
  funext i
  cases i <;> simp [syndrome, x]

theorem syndrome_failure (P : Fin k ⊕ R → Law Bool)
    (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (fun e => F.candidate (F.syndrome e) ≠ e) ≤ 1/(k:ℝ)^5 := by
  refine (Law.prob_mono _ ?_).trans (F.common P hp)
  exact fun e h => of_not_not fun he => h (F.candidate_eq e he)

end Family
end UnitaryQFT.Seed
