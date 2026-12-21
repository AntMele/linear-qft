import LinearQFT.Memory.Cost
import LinearQFT.Classical.Batch

/-!
Lemma IV.4 and the bit-storage assertion of Appendix C. The table is built
once. Both syndromes then use the same read-only grid and scratch rows.
-/

namespace LinearQFT
open DecodeRAM Decoder Compact Factory Resource

set_option synthInstance.maxSize 512 in
def DecodingBound {A : Family} (E : Explicit A) (t p : ℕ) : Prop :=
    let i := A.pick t
    let m := A.batch i
    let h := A.size i
    let C := A.code i
    let a := E.tables t
    let g := grid h A.d A.D a
    t ≤ m ∧ m ≤ A.batch 0 + A.ratio * t ∧
    Tables C.graph (Grid.mem g) ∧ C.graph.Regular A.d ∧ C.graph.Bounded A.D ∧
    (∀ z : Fin m → Word p, (∀ k : Fin p, ((layer z k).card : ℝ) ≤ A.tau * m) →
      solvePacked g (C.graph.sums z) = z) ∧
    (∀ o : Checks p h, packed g o = compute a A.d A.D o) ∧
    E.graphTime t ≤ E.factor * m * bits (m+2)^E.polyDegree ∧
    batchTime m h p A.d A.D a ≤ decodeFactor A.d A.D * (m*p) * bits (m*p+2) ∧
    Stores (Storage h p A.d A.D) (space h p A.d A.D) ∧
    space h p A.d A.D ≤ memFactor A.d A.D * (h*p + h*bits (m+2))

theorem modular_recovery_with_space {A : Family} (E : Explicit A)
    (t p : ℕ) (hp : 0 < p) :
    DecodingBound E t p := by
  let C := A.code (A.pick t)
  have he := E.tables_correct t
  have hh := Nat.zero_lt_of_lt (A.size_gt (A.pick t))
  exact ⟨A.pick_lower _,A.pick_upper _,tables he C.regular C.bounded,C.regular,C.bounded,
    fun _ hz => recover C he hz,packed_eq C he,E.graph_time _,batch_time C he hh hp,
    storage_bits _ _ _ _,space_bound hh hp⟩

end LinearQFT
