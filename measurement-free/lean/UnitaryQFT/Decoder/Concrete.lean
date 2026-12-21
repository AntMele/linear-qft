import UnitaryQFT.Decoder.Action
import UnitaryQFT.Decoder.Orbit

/-! The first-scale syndrome stores only nine bits per bucket.
We use its entries to reconstruct the checks at every scale. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Decoder Finset
open scoped symmDiff Classical
variable {t k : ℕ}

theorem concrete (t : ℕ) :
    ∃ (Q : Partitions (Position t)) (mate : Mate (Position t)),
      Nonempty Q.Refinement ∧ Q.Separated mate t ∧
        ∀ u ≤ t, ∀ c i, (Q.bucket u c i).card = 2^(8*u) := by
  obtain ⟨α,hα⟩ := nine_colors
  have ha := move_free (t:=t) hα
  obtain ⟨Q,hq,hs,hb⟩ := orbit_partitions (moveBy α) ha.zero ha.add ha.free
  obtain ⟨m,hm⟩ := separated_of_moves hα Q hs
  exact ⟨Q,m,hq,hm,hb⟩

namespace Partitions
variable {I : Type} [Fintype I] [DecidableEq I] (Q : Partitions I)

def buckets (c : Color) := univ.image (Q.bucket 1 c)

theorem bucket_size (h : ∀ c i, (Q.bucket 1 c i).card = 256) (c : Color) :
    (Q.buckets c).card * 256 = Fintype.card I := by
  have hh : (Q.buckets c).biUnion id = univ := by
    apply eq_univ_of_forall
    intro i
    exact mem_biUnion.mpr ⟨Q.bucket 1 c i,mem_image_of_mem _ (mem_univ i),Q.mem _ _ _⟩
  have hd : Set.PairwiseDisjoint (↑(Q.buckets c) : Set (Finset I)) id := by
    intro A hA B hB hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨y,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun i hi hj =>
      hn ((Q.same _ _ x i hi).symm.trans (Q.same _ _ y i hj))
  calc
    _ = ∑ _ ∈ Q.buckets c, (256:ℕ) := by simp
    _ = ∑ S ∈ Q.buckets c, (id S).card := by
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hS
      exact (h c i).symm
    _ = _ := by rw [← card_biUnion hd,hh,card_univ]

abbrev Rows := Σ c : Color, ↥(Q.buckets c)

theorem row_count (h : ∀ c i, (Q.bucket 1 c i).card = 256) :
    256 * (9 * Fintype.card Q.Rows) = 81 * Fintype.card I := by
  have hh : Fintype.card Q.Rows * 256 = 9*Fintype.card I := by
    rw [Fintype.card_sigma,sum_mul]
    simp only [Fintype.card_coe,Q.bucket_size h]
    simp [Color]
  omega

def compact (X : Finset I) (row : Q.Rows) : Check 1 :=
  ∑ j ∈ row.2.val, if j ∈ X then (1,Q.addr 1 row.1 j) else 0

def read (r : Q.Rows → Check 1) (c : Color) (i : I) :=
  r ⟨c,Q.bucket 1 c i,mem_image_of_mem _ (mem_univ i)⟩

theorem read_compact (X : Finset I) : Q.read (Q.compact X) = Q.checks X 1 := rfl

theorem compact_xor (X E : Finset I) : Q.compact (X ∆ E) = Q.compact X + Q.compact E := by
  funext row
  obtain ⟨c,S,hS⟩ := row
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  exact Q.checks_xor X E 1 c i

end Partitions
end UnitaryQFT.Voting
