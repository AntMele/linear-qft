import UnitaryQFT.Product.PortScale

/-! Assign the same binary table to every base vertex at every level.
Only the lifted graph mixing estimate remains as a graph premise. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M p a j t g k : ℕ} [NeZero M] [NeZero p] {C : Type} [Fintype C] [DecidableEq C]

def mixing (a g : ℕ) (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) : Prop :=
  ∀ n, 2*a ≤ n → Even n → (G n).Mix g

omit [DecidableEq C] in
theorem design (M : ℕ) [NeZero M] (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hc : Fintype.card C = (2*k)^10)
    (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) (hm : mixing a g G) :
    ∃ A : Ports (2^k) → C → Bool, localTests M a g (fun n => assign (G n) A) := by
  have hk' : 0 < k := by omega
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by rw [hc]; positivity)
  obtain ⟨A,h₁,h₂⟩ := exists_table M (by positivity) (small hk hb hc)
  refine ⟨A,fun n hn he => ?_⟩
  exact ⟨hm n hn he,sends (G n) A h₁,detects (G n) A h₂,
    sends (G n).rev A h₁,detects (G n).rev A h₂⟩

theorem checked_tree (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) (ha : 0 < a) (hm : mixing a g G)
    (ht : t < 4^j) (hs : density k g * t ≤ span a j * p) :
    ∃ A : Ports (2^k) → C → Bool,
      (flat M a j (fun n => assign (G n) A)).kills (fun x y =>
       four p (threshold k) (x ∘ (enumeration (span a j) C).symm) +
       four p (threshold k) (y ∘ (enumeration (span a j) C).symm)) t := by
  obtain ⟨A,hA⟩ := design M hk hb hc G hm
  exact ⟨A,flat_kills hp hk hb hg hc _ ha hA ht hs⟩

end UnitaryQFT.Product.Cyclic.Port
