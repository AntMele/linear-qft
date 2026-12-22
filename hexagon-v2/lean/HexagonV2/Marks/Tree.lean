import HexagonV2.Marks.Raw

/-!
# A linear-size, logarithmic-depth sparse subset sampler

The decoder accepts exactly the prescribed bits on the root-to-leaf
paths. We combine the failure bits once, after all levels.
-/

noncomputable section
namespace HexagonV2.Marks
open LinearQFT LinearQFT.Circuit Finset

variable {A B C I J : Type} [Reg A] [Reg B] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ}

open HexagonV2.Physical HexagonV2.Scan

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


structure Tree (d c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Leaves (2^d) → Coins
  expected : Leaves (2^d) → Coins
  decode : Bool × Coins → Leaves (2^d) × Coins × Bool
  width_le : width Coins + 2 ≤ 2*2^d
  price_le : ∀ x, price (mask x) ≤ 2*d*price x
  computes : Computes decode (c*2^d) (c*(d+1))
  valid : ∀ x b z, ((decode (b,z)).1=x ∧ (decode (b,z)).2.2=true) ↔
      b=live x ∧ Fits (mask x) (expected x) z
  correct : ∀ x b z, b=live x → Fits (mask x) (expected x) z →
      decode (b,z)=(x,mask x,true)
attribute [instance] Tree.reg Tree.finite Tree.decEq

open HexagonV2.Arithmetic

theorem tree : ∃ c : ℕ, ∀ d : ℕ, Nonempty (Tree d c) := by
  obtain ⟨a,c,h⟩ := raw_exists
  obtain ⟨k,hk⟩ := threshold_cost
  refine ⟨a+c+2*k+100,?_⟩
  intro d
  obtain ⟨T⟩ := h d
  let f := fun z : Bool × T.Coins =>
    let v := T.run z
    (v.1,v.2.1,decide (v.2.2 = zeros T.Coins))
  refine ⟨⟨T.Coins,T.mask,T.expected,f,T.width_le,T.price_le,?_,?_,?_⟩⟩
  · have hh := ((Computes.copy (Leaves (2^d) × T.Coins)).tensor
      (clear_cost hk T.Coins)).input (Wiring.assoc _ _ _).symm
    have hc := T.computes.seq (hh.output (Wiring.assoc _ _ _))
    apply hc.mono
    · have hp : 0 < 2 ^ d := by positivity
      have hw := T.width_le
      have ha := Nat.mul_le_mul_left a (show 1 ≤ 2^d from hp)
      have hd := Nat.mul_le_mul_right (c+54) (Nat.sub_le (2^d) 1)
      have he := Nat.mul_le_mul_left k (show width T.Coins+1 ≤ 2*2^d by omega)
      simp only [Leaves,width_prod,width_array,Fintype.card_fin,width_bool,mul_one]
      ring_nf at ha hd he ⊢
      omega
    · have hw := T.width_le
      have hl : Nat.clog 2 (width T.Coins) ≤ d+1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by rw [pow_succ]; omega)
      have he := Nat.mul_le_mul_left k (Nat.add_le_add_right hl 1)
      ring_nf at he ⊢
      omega
  · intro x b z
    simpa only [f,decide_eq_true_eq] using T.valid x b z
  · intro x b z hb hz
    obtain ⟨h₁,h₂⟩ := (T.valid x b z).mpr ⟨hb,hz⟩
    simp [f,h₁,h₂,T.correct x b z hb hz]

end HexagonV2.Marks
