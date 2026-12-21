import UnitaryQFT.Product.FiniteGraphs

/-! A recursive check with no graph hypotheses. We construct graphs
only for the finite range of widths visited by the recursion. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset
open scoped Classical
variable {M p a j t k b : ℕ} [NeZero M] [NeZero p] {C : Type} [Fintype C] [DecidableEq C]

def loss (k b : ℕ) := 4*Net.penalty b (10*k) ((2*k)^6) (k^2)

def below (M N k : ℕ) (G : ∀ i, Net p b (Fin i) C) : Prop :=
  ∀ n, 0 < n → n ≤ N → (G n).Mix (k^2) ∧ (G n).Sends M ∧ (G n).Detects M ((2*k)^6) ∧
        (G n).rev.Sends M ∧ (G n).rev.Detects M ((2*k)^6)

theorem finite_tree (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ b) (hupp : b ≤ 2^k)
    (hc : Fintype.card C = (2*k)^10)
    (G : ∀ n : ℕ, Net p b (Fin n) C) (ha : 0 < a) (hm : below M (span a j) k G)
    (ht : t < 4^j) (hs : loss k b * t ≤ span a j * p) :
    (tree M a G j).kills (fun u v => four p (b^10) u + four p (b^10) v) t := by
  induction j generalizing t with
  | zero =>
    have hz : t = 0 := by simpa using ht
    have hd : 4 ≤ b^10 := by
      exact (show 4 ≤ b from (show 4 ≤ k by omega).trans ((Nat.le_self_pow (by decide : 12 ≠ 0) k).trans hb)).trans (Nat.le_self_pow (by decide) _)
    subst t
    rw [tree]
    exact bottom_kills hp hd
  | succ j ih =>
    rw [twice,mul_assoc] at hs
    rw [twice] at hm
    have ht' : t/4 < 4^j := by rw [pow_succ] at ht; omega
    have hs' : loss k b * (t/4) ≤ span a j * p := by
      have hh := Nat.mul_le_mul_left (loss k b) (show t/4*4 ≤ t by omega)
      rw [← mul_assoc] at hh
      omega
    have hu : Net.penalty b (10*k) ((2*k)^6) (k^2) * t ≤ half a j * p := by
      unfold loss span at hs
      rw [mul_assoc,mul_assoc 2] at hs
      omega
    have dn : 2*a ≤ half a j := Nat.le_mul_of_pos_right _ (by positivity)
    have hv (n : ℕ) (hn : half a j ≤ n) (he : n ≤ span a j) :
        (G n).Valid M (b^10) (10*k) ((2*k)^6) (k^2) t := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm n (by omega) (by omega)
      refine Net.flexible hp hk hb hupp le_rfl hc ?_ ?_ _ h₁ h₂ h₃ h₄ h₅
      · rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
        exact Nat.mul_pos (by omega) (NeZero.pos _)
      · rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
        exact hu.trans (Nat.mul_le_mul_right _ hn)
    have he : half a j ≤ span a j := by unfold span; omega
    rw [tree]
    exact fork_kills _ _ _ _ _ (hv (span a j) he le_rfl)
      (hv _ le_rfl he) (ih (fun n hn he => hm n hn (by omega)) ht' hs')

def flatten (M a j : ℕ) (G : ∀ i : ℕ, Net p b (Fin i) C) :=
  (tree M a G j).renumber (enumeration _ _) (numbering _ _)

theorem tree_exists (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ b) (hupp : b ≤ 2^k)
    (hc : Fintype.card C = (2*k)^10) (ha : 0 < a)
    (hn : 4*(span a j:ℝ)*p < Real.exp (((k^2:ℕ):ℝ)^2/32))
    (ht : t < 4^j) (hs : loss k b * t ≤ span a j * p) :
    ∃ G : ∀ n, Net p b (Fin n) C,
      (flatten M a j G).kills (fun x y =>
       four p (b^10) (x ∘ (enumeration (span a j) C).symm) +
       four p (b^10) (y ∘ (enumeration (span a j) C).symm)) t := by
  obtain ⟨G,hh⟩ := tables (M := M) hk hb hupp hc hn
  exact ⟨G,Check.renumber_kills _ _ _ (finite_tree hp hk hb hupp hc G ha hh ht hs)⟩

end UnitaryQFT.Product.Cyclic.Sample
