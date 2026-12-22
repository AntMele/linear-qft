import HexagonV2.Depth.Readout

/-!
# Why two outputs must see the changed inputs

Suppose one low and one high output wire both lie outside the cone of
the two six-wire windows. The three Fourier inputs require the outcomes
00, 11 and 01. On the common unshifted state these three disjoint events
would all have probability above one third.
-/
noncomputable section
namespace HexagonV2.Target
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (loss)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n a w : ℕ} {V : Sq A}
  {U : Sq (Fin (w+a) → Bool)} {ε : ℝ} (T : Target n V) (e : Pos A ≃ Fin w)

def windows (hn : 6 ≤ n) (a : ℕ) :=
  ((Inputs.window hn 0) ∪ (Inputs.window hn (n/2))).image (T.wire e a)

theorem twelve (hn : 6 ≤ n) (a : ℕ) : (T.windows e hn a).card ≤ 12 :=
  card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (Inputs.window_card hn 0) (Inputs.window_card hn (n/2))))

theorem shifted_readout (hn : 6 ≤ n) (hu : IsIso U)
    (hd : Process.diamond (dataChannel e U) (Process.single V) ≤ ε)
    (i j : Fin n) (b : ℕ) (u v : Bool)
    (hi : atBit (-((2:Word n)^b)) i = u) (hj : atBit (-((2:Word n)^b)) j = v)
    (hc : Commute (event (pairEvent (T.wire e a i) (T.wire e a j) u v))
      (U * T.shift e a b * Uᴴ)) :
    loss (event (pairEvent (T.wire e a i) (T.wire e a j) u v))
      (U *ᵥ loadWith e a *ᵥ T.start 0) ≤ ε/2 + 1/8 := by
  let R := event (pairEvent (T.wire e a i) (T.wire e a j) u v)
  let ψ := U *ᵥ loadWith e a *ᵥ T.start ((2:Word n)^b)
  let φ := U *ᵥ loadWith e a *ᵥ T.start 0
  let W := U * T.shift e a b * Uᴴ
  have hw : IsIso W := (hu.mul (T.shift_iso e a b)).mul (adj_iso hu)
  have he : len (ψ - W *ᵥ φ) ≤ 1/8 := by
    have hh : W * U = U * T.shift e a b := by
      unfold W; rw [Matrix.mul_assoc _ Uᴴ,hu.gram,Matrix.mul_one]
    unfold φ; rw [mulVec_mulVec _ W U,hh,← mulVec_mulVec]
    unfold ψ
    rw [← mulVec_sub,hu]
    exact T.shift_close e hn a b
  have hψ : len ψ = 1 := by unfold ψ; rw [hu,loadWith_iso,T.norm_start]
  have hφ : len φ = 1 := by unfold φ; rw [hu,loadWith_iso,T.norm_start]
  calc
    loss R φ = loss R (W *ᵥ φ) := (loss_preserved hw hc).symm
    _ ≤ loss R ψ + len (ψ - W *ᵥ φ) := loss_change (event_iso _) hψ ((hw _).trans hφ)
    _ ≤ _ := add_le_add (T.readout e hu hd i j _ u v hi hj) he

theorem hits (hn : 6 ≤ n) (hu : IsIso U) (he : ε < 1)
    (hd : Process.diamond (dataChannel e U) (Process.single V) ≤ ε)
    (S : Finset (Fin (w+a)))
    (hs : ∀ O, Supported (T.windows e hn a) O → Supported S (U * O * Uᴴ))
    (i j : Fin n) (hi : i.val < n/2) (hj : n/2 ≤ j.val) :
    T.wire e a i ∈ S ∨ T.wire e a j ∈ S := by
  by_contra! h
  have outside : Disjoint {T.wire e a i,T.wire e a j} S := by
    simp [Finset.disjoint_insert_left,h]
  have hc (b : ℕ) (hb : b = 0 ∨ b = n/2) (u v : Bool) :
      Commute (event (pairEvent (T.wire e a i) (T.wire e a j) u v))
        (U * T.shift e a b * Uᴴ) := by
    apply Supported.commute (pair_support _ _ _ _) _ outside
    apply hs
    apply (T.shift_local e hn a b).mono
    apply image_mono
    rcases hb with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hz := T.readout e hu hd i j 0 false false (by simp) (by simp)
  have h₁ := T.shifted_readout e hn hu hd i j 0 true true
    (by rw [Inputs.output_bit 0 (by omega)]; simp)
    (by rw [Inputs.output_bit 0 (by omega)]; simp) (hc 0 (.inl rfl) _ _)
  have h₂ := T.shifted_readout e hn hu hd i j (n/2) false true
    (by rw [Inputs.output_bit _ (by omega)]; simp [hi])
    (by rw [Inputs.output_bit _ (by omega)]; simp [hj]) (hc _ (.inr rfl) _ _)
  have hall := three_events (T.wire e a i) (T.wire e a j)
    (show len (U *ᵥ loadWith e a *ᵥ T.start 0) = 1 by rw [hu,loadWith_iso,T.norm_start])
  linarith

end HexagonV2.Target
