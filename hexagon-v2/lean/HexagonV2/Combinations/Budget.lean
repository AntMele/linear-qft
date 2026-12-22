import HexagonV2.Combinations.Weights

/-!
# Paying for every marked bit

The main degree pays for its label, its share of the route, and
the local reads. The filler degree pays for comparisons. We
reserve three bits for the choice of branch.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}

open HexagonV2.Lookup HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)
  (F : ∀ S, Bank S p q t g m D u b)


namespace Setup

variable (Z : Setup p q t g s c r e B)
  (T' : HexagonV2.Degrees.Sampler (2^Z.w) p a)
  (R' : Replicator (2^Z.w) n p Z.k c)
  (K' : Checker n p (2^Z.h) r)
  (L' : BatchReader n Z.h Z.k (Z.D+2) Z.u e)
  {y : Transport.Degrees (2^Z.w) p} (z : Trial n Z.h p)

theorem totals (ha : active y.1 y.2) :
    occupancy (book R' y z) = degree y.1 ∧
    due q (book R' y z) = weight q (book R' y z) + 3*p*degree y.2 := by
  have hh : 0 < 2^Z.h := by positivity
  have hreq : Requested (need Z.h y) (path R' Z.h y) := by
    intro V _
    exact Z.requested R' ha
  have ht := sufficient (Z.sized y.1 y.2) hh
  obtain ⟨C⟩ := coverage (u:=y.1) hreq hh (fun i => (le_max_left _ _).trans (ht i))
  obtain ⟨F⟩ := coverage (u:=y.2) hreq hh (fun i => (le_max_right _ _).trans (ht i))
  exact ⟨occupied z.1 C y.2, due_eq z.1 F y.1⟩

theorem heavy (ha : active y.1 y.2)
    (hr : regular q t g Z.D (book R' y z)) :
    100 * (p*degree y.1) ≤ weight q (book R' y z) := by
  have hh := weight_lower Z.span hr
  rwa [(Z.totals R' z ha).1, mul_assoc] at hh

theorem copy_sort (ha : active y.1 y.2) :
    price (R'.mask (need Z.h y)) +
      price (K'.mask (book R' y z).1) ≤ 2*(p*degree y.1) + 2*(p*degree y.2) := by
  have ha₁ : price (R'.mask (need Z.h y)) ≤ p*(degree y.1 + degree y.2) :=
    (R'.batch_price y (Z.need_bound ha)).trans (Nat.mul_le_mul_right _ Z.costCopy)
  have ha₂ := sort_bound K' Z.costSort (Z.requested R' ha) (Z.sized y.1 y.2)
  exact (Nat.add_le_add ha₁ ha₂).trans (le_of_eq (by ring))

theorem enough (ha : active y.1 y.2)
    (hr : regular q t g Z.D (book R' y z))
    (hw : within q Z.D Z.k Z.u (book R' y z)) :
    fullCost T' R' K' L' q y z + 3 ≤ due q (book R' y z) := by
  have hb := base_bound T' Z.large y
  have hh := Z.heavy R' z ha hr
  have hc := Z.copy_sort R' K' z ha
  have hl := table_price Z L' hr hw
  have hn : 1 ≤ p*degree y.1 := Nat.mul_pos (by have := Z.large; omega) ha.1
  rw [(Z.totals R' z ha).1, mul_assoc] at hl
  rw [mul_assoc] at hb
  rw [fullCost,extraMask,price_prod,price_prod,(Z.totals R' z ha).2, mul_assoc 3]
  dsimp only
  omega

theorem overflow (ha : active y.1 y.2)
    (hr : regular q t g Z.D (book R' y z))
    (hw : ¬within q Z.D Z.k Z.u (book R' y z)) :
    baseCost T' y + 3 + 8*2^p ≤ due q (book R' y z) := by
  have hb := base_bound T' Z.large y
  have hh := Z.heavy R' z ha hr
  have ho := over_limit Z hr hw
  have hn : 1 ≤ p*degree y.1 := Nat.mul_pos (by have := Z.large; omega) ha.1
  rw [mul_assoc] at hb
  rw [(Z.totals R' z ha).2]
  omega

end Setup

end HexagonV2.Ports
