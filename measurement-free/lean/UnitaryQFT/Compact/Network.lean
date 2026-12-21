import UnitaryQFT.Compact.Move

/-! The finite neighbor program used by the encoder supplies a graph from four input slots to one output slot on average. Its expansion guarantees that the process terminates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


structure Network where
  reader : Reader
  bits : ℕ
  ok : ∀ p : ℕ, Valid (neighbor reader p) bits (μ*width reader (p+1))

theorem lift_graph (K : Expanders.Seed) (p : ℕ)
    (hn : m = count (p+1) K.r) (hm : n = rows (p+1) K.r)
    (a : Ports m n 1024) (ha : ∀ i j, Fin.cast hm (a i j) =
      K.address ((leftIndex (p+1) K.r).symm (Fin.cast hn i)) j) :
    Valid a (slots K.r) (μ*m) := by
  subst m n
  have he : graph a = K.graph (p+1) := by
    have hh : a = fun i => K.address ((leftIndex (p+1) K.r).symm i) :=
      funext fun i => funext (ha i)
    rw [hh];rfl
  refine ⟨by decide,he.symm ▸ K.expands _,he.symm ▸ K.regular _,?_,?_⟩
  · intro j
    rw [he]
    exact lt_of_le_of_lt (K.bounded _ j) Nat.lt_two_pow_self
  · have := rows_room (p+1) K.positive
    omega

theorem network : Nonempty Network := by
  obtain ⟨K⟩ := seed_exists
  exact ⟨⟨standard K,slots K.r,fun p =>
    lift_graph K p (width_eq K (p+1)) (rows_eq K p) _ (neighbor_eq K p)⟩⟩

namespace Network

def slotsAt (r : Network) (p : ℕ) := width r.reader p

def steps (r : Network) (p : ℕ) := r.reader.start+2*(p+1)+1

def ports (r : Network) (p : ℕ) :
    Ports (r.slotsAt (p+1)) (r.slotsAt p) 1024 :=
  let v := Encoder.fill (neighbor r.reader p)
  fun i j => v[i][j]

theorem valid (r : Network) (p : ℕ) :
    Valid (r.ports p) r.bits (μ*r.slotsAt (p+1)) := by
  have h : r.ports p = neighbor r.reader p := by funext i j;simp [ports,Encoder.fill]
  rw [h]
  exact r.ok p

theorem reaches (r : Network) {p : ℕ} (x : Marks (r.slotsAt (p+1)))
    (hx : ((support x).card:ℝ) ≤ μ*r.slotsAt (p+1)) {i} (hi : x i = true) :
    ∃ l, paths (r.ports p) (r.steps p) x (i,l) = true := by
  have hr := r.valid p
  apply routed hr.positive hr.regular hr.spread hx _ hi
  have ht := (card_le_univ (support x)).trans_eq (Fintype.card_fin _)
  apply ht.trans_lt
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

end Network

end Compact

end UnitaryQFT.Preprocessing.Wired
