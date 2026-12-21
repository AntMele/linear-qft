import UnitaryQFT.Product.VariableScale

/-! Construction of the cyclic tests for every modulus and every depth.
All graphs and port tables are supplied by the existence proofs.
Unlike the constant-degree claim of the paper, these bounds lose
a polylogarithmic factor in the allowable weight. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Matrix
open scoped Classical
variable {M p a j t n u v : ℕ} [NeZero M] [NeZero p]

def coordinate (N : ℕ) := Fin ((2*scale N)^10)
instance (N : ℕ) : Fintype (coordinate N) := inferInstanceAs (Fintype (Fin _))
instance (N : ℕ) : DecidableEq (coordinate N) := inferInstanceAs (DecidableEq (Fin _))

theorem card_coordinate (N : ℕ) :
    Fintype.card (coordinate N) = (2*scale N)^10 := Fintype.card_fin _

theorem block_length (N : ℕ) :
    Fintype.card (coordinate N) ≤ 1024*(2^80 * digits N)^3 := by
  rw [card_coordinate,mul_pow]
  have hq : 1 ≤ scale N := (show 1 ≤ 1048576 by decide).trans (scale_min N)
  apply Nat.mul_le_mul_left _
  apply le_trans (Nat.pow_le_pow_right hq (by decide : 10 ≤ 4*3))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (scale_upper N) _

theorem high_degree (N : ℕ) : (scale N ^12)^2 ≤ (2^80 * digits N)^6 := by
  rw [← pow_mul,show 12*2 = 4*6 by decide,pow_mul]
  exact Nat.pow_le_pow_left (scale_upper N) _

def modulusCut (N : ℕ) := (scale N ^12)^10
def capacity (N j : ℕ) :=
  min (4^j-1) (N / loss (scale N) (scale N ^12))

theorem capacity_lower (N j : ℕ) :
    min (4^j-1) (N / (6100000*(2^80*digits N)^11)) ≤ capacity N j := by
  have hq : 0 < scale N := lt_of_lt_of_le (by decide : 0 < 1048576) (scale_min N)
  have he : 0 < loss (scale N) (scale N ^12) := by unfold loss Net.penalty; positivity
  exact min_le_min le_rfl (Nat.div_le_div_left (log_loss N) he)

private theorem all_graphs (M p n : ℕ) [NeZero M] [NeZero p] :
    ∃ G : ∀ i, Net p (scale (n*p)^12) (Fin i) (coordinate (n*p)),
      below M n (scale (n*p)) G :=
  tables (scale_min _) le_rfl (scale_degree _) (card_coordinate _) (scale_covers _ _)

def family (M p n : ℕ) [NeZero M] [NeZero p] := Classical.choose (all_graphs M p n)

def checks (M p a j : ℕ) [NeZero M] [NeZero p] :=
  flatten M a j (family M p (span a j))

abbrev Labels (M p n : ℕ) := Grid M (Fin (positions n (coordinate (n*p))))

def wt (p n : ℕ) [NeZero p] (x : Labels M p n) :=
  four p (modulusCut (n*p)) (x ∘ (enumeration n (coordinate (n*p))).symm)

theorem kills (hp : M+1 = 2^p) (ha : 0 < a) (j : ℕ) :
    (checks M p a j).kills (fun x y => wt p (span a j) x + wt p (span a j) y)
      (capacity (span a j*p) j) := by
  refine Check.renumber_kills _ _ _ (finite_tree (j := j) (t := capacity (span a j*p) j)
    hp (scale_min (span a j*p)) le_rfl (scale_degree _) (card_coordinate _)
    (family M p (span a j)) ha (Classical.choose_spec (all_graphs M p (span a j))) ?_ ?_)
  · have hh : 0 < (4:ℕ)^j := by positivity
    unfold capacity
    omega
  · rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

def cut (M p n t : ℕ) [NeZero M] [NeZero p] :=
  support M p (modulusCut (n*p)) n t (coordinate (n*p))

theorem screens_sparse (hp : M+1 = 2^p) (ha : 0 < a)
    (ht : u+v ≤ capacity (span a j*p) j)
    (x y : Grid M (Fin (span a j) × coordinate (span a j*p))) :
    let F := checks M p a j
    screens F.Aᵀ F.Bᵀ (cut M p (span a j) u) (cut M p (span a j) v)
      (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  apply Check.screen
  intro l hl m hm
  exact kills hp ha j l m ((support_weight _ hl _ hm).trans ht)

end UnitaryQFT.Product.Cyclic.Sample
