import UnitaryQFT.Product.Tree

/-! A depth-j family of tests removes every pair of labels of combined
weight at most t if t < 4^j and the top level satisfies the density bound.
No new density assumption is needed at smaller levels. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix
open scoped Classical
variable {M p b D R T g t n m l a j k : ℕ} [NeZero p] {C : Type} [Fintype C] [DecidableEq C]

def density (k g : ℕ) := 4*Net.penalty (2^k) (10*k) ((2*k)^6) g
def threshold (k : ℕ) := (2^k)^10

/-- Only powers of two times the smallest side occur in this tree. -/
def localTests (M a g : ℕ) (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) : Prop :=
  ∀ i, let H := G (half a i)
       H.Mix g ∧ H.Sends M ∧ H.Detects M ((2*k)^6) ∧ H.rev.Sends M ∧ H.rev.Detects M ((2*k)^6)

theorem tree_kills [NeZero M] (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) (ha : 0 < a) (hm : localTests M a g G)
    (ht : t < 4^j) (hs : density k g * t ≤ span a j * p) :
    (tree M a G j).kills (fun u v => four p (threshold k) u + four p (threshold k) v) t := by
  induction j generalizing t with
  | zero =>
    have hz : t = 0 := by simpa using ht
    have hd : 4 ≤ threshold k := by
      exact (show 4 ≤ 2^k from (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2 ≤ k by omega))).trans (Nat.le_self_pow (by decide) _)
    subst t
    rw [tree]
    exact bottom_kills hp hd
  | succ j ih =>
    rw [twice,mul_assoc] at hs
    have ht' : t/4 < 4^j := by rw [pow_succ] at ht; omega
    have hs' : density k g * (t/4) ≤ span a j * p := by
      have hh := Nat.mul_le_mul_left (density k g) (show t/4*4 ≤ t by omega)
      rw [← mul_assoc] at hh
      omega
    have hu : Net.penalty (2^k) (10*k) ((2*k)^6) g * t ≤ half a j * p := by
      unfold density span at hs
      rw [mul_assoc,mul_assoc 2] at hs
      omega
    have dn : 2*a ≤ half a j := Nat.le_mul_of_pos_right _ (by positivity)
    have hv (i : ℕ) (hn : half a j ≤ half a i) :
        (G (half a i)).Valid M (threshold k) (10*k) ((2*k)^6) g t := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm i
      refine Net.scale hp hk hb hg hc ?_ ?_ _ h₁ h₂ h₃ h₄ h₅
      · rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
        exact Nat.mul_pos (by omega) (NeZero.pos _)
      · rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
        exact hu.trans (Nat.mul_le_mul_right _ hn)
    have hspan : half a (j+1) = span a j := by unfold span half; ring
    have hl := hv (j+1) (by rw [hspan]; unfold span; omega)
    rw [hspan] at hl
    rw [tree]
    exact fork_kills _ _ _ _ _ hl (hv j le_rfl) (ih ht' hs')

end UnitaryQFT.Product.Cyclic
