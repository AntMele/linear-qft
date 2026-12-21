import UnitaryQFT.Decoder.Estimates
import UnitaryQFT.Shifts.SeedRows
import UnitaryQFT.Encoding.Shear

/-! The integer matrices for Appendix I encode the same bits as the
recursive code in Appendix F. We keep the cost of the transposed
network as well, since this is the one acting on Fourier states. -/
noncomputable section
namespace UnitaryQFT.Readout.Lift
open Encoding LinearQFT Matrix Finset Voting Voting.Protection Batch

variable {I J R Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] {k g l t : ℕ}

def Binary (A : Matrix J I ℤ) (f : Finset I → Finset J) : Prop :=
  ∀ X, A.map (fun v => (v : ZMod 2)) *ᵥ fromPlaces X = fromPlaces (f X)

omit [Fintype Y] in
theorem Binary.seq {A : Matrix J I ℤ} {B : Matrix Y J ℤ}
    {f : Finset I → Finset J} {h : Finset J → Finset Y} (ha : Binary A f) (hb : Binary B h) :
    Binary (B*A) (fun X => h (f X)) := by
  intro X
  rw [← hb,← ha,mulVec_mulVec]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype Y] in
theorem Binary.bits {A : Matrix Y (Fin k) ℤ} {f : Finset (Fin k) → Finset Y}
    (ha : Binary A f) :
    Seed.encode A = fun x => indicator (f (support x)) := by
  funext x i
  have he : (((A *ᵥ Seed.digits x) i : ℤ) : ZMod 2) = fromPlaces (f (support x)) i := by
    rw [← ha]
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply]
    apply sum_congr rfl
    intro j _
    cases hj : x j <;> simp [Seed.digits,hj,fromPlaces,support]
  apply Bool.eq_iff_iff.mpr
  simp only [Seed.encode,Seed.oddBit,indicator,decide_eq_true_eq]
  change ¬ ((2:ℕ):ℤ) ∣ _ ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he]
  simp [fromPlaces]

omit [Fintype J] in
theorem pad (a : I ↪ J) : Binary (Batch.padding a) (fun X => X.map a) := by
  intro X
  funext j
  by_cases h : ∃ i, a i = j
  · obtain ⟨i,rfl⟩ := h
    simp [mulVec,dotProduct,Batch.padding,fromPlaces,apply_ite Int.cast]
  · have hh := not_exists.mp h
    simp [mulVec,dotProduct,Batch.padding,hh,fromPlaces,mem_map]

theorem repeat_network (I : Type) [Fintype I] [DecidableEq I] (hk : 0 < k) (hl : k ≤ 2^l) :
    ∃ A : Matrix (I × Fin (2*l+1)) I ℤ,
      Both A (Fintype.card (I × Fin (2*l+1))) ∧ Binary A (Repeat.code I hk hl).enc := by
  let A : Matrix (I × Fin (2*l+1)) I ℤ := Matrix.of fun z i => if z.1 = i then 1 else 0
  have he : wires A = Fintype.card (I × Fin (2*l+1)) := by
    rw [wires,sum_comm]
    simp [A,apply_ite Int.natAbs]
  refine ⟨A,he ▸ both_layer (fun i j => by simp [A]; tauto),?_⟩
  intro X
  change _ = fromPlaces (Repeat.encode l X)
  funext i
  simp [A,Repeat.encode,mulVec,dotProduct,fromPlaces,apply_ite Int.cast]

def grouped (g : ℕ) (A : Matrix R I ℤ) : Matrix (Fin g × R) (Fin g × I) ℤ :=
  Matrix.of fun u v => if u.1 = v.1 then A u.2 v.2 else 0

omit [DecidableEq I] [DecidableEq R] in
theorem grouped_cost {A : Matrix R I ℤ} (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (g : ℕ) :
    Both (grouped g A) (g*wires A) := by
  have he : wires (grouped g A) = g*wires A := by
    simp [wires,Fintype.sum_prod_type,grouped,apply_ite Int.natAbs]
  rw [← he]
  apply both_layer
  intro i j
  by_cases h : i.1 = j.1 <;> simp [grouped,h,ha]

theorem Binary.grouped_map {A : Matrix R I ℤ} (H : Checks k I R) (ha : Binary A H.enc) :
    Binary (grouped g A) (side H) := by
  intro X
  funext ⟨j,r⟩
  have h := congrFun (ha (row X j)) r
  rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_eq_single j]
  · simpa [grouped,mulVec,dotProduct,side,joinRows,fromPlaces,Protection.row] using h
  · intro j' _ hj'
    simp [grouped,Ne.symm hj']
  · simp

omit [Fintype Y] in
theorem Binary.systematic {A : Matrix Y I ℤ} {f : Finset I → Finset Y}
    (ha : Binary A f) :
    Binary (stack 1 A) (fun X => X.disjSum (f X)) := by
  intro X
  funext i
  cases i with
  | inl i =>
    simp [stack,mulVec,dotProduct,Matrix.one_apply,fromPlaces,apply_ite Int.cast]
  | inr i =>
    simpa [stack,mulVec,fromPlaces] using congrFun (ha X) i

theorem protect_network (H : Checks k I R) (C : Code k (Fin g × R) Y)
    {A : Matrix R I ℤ} (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hA : Binary A H.enc)
    (hc : wires A ≤ 81*Fintype.card I) {B : Matrix Y (Fin g × R) ℤ}
    (hb : Both B (84*Fintype.card Y)) (hB : Binary B C.enc)
    (a : J ↪ Fin g × I) :
    ∃ M : Matrix ((Fin g × I) ⊕ Y) J ℤ,
      Both M (84*Fintype.card ((Fin g × I) ⊕ Y)) ∧
        Binary M ((protectedCode H C).shorten a).enc := by
  have h := (both_padding a).seq (both_one.pair ((grouped_cost ha g).seq hb))
  refine ⟨_,h.mono ?_,(pad a).seq ((hA.grouped_map H).seq hB).systematic⟩
  have hj := Fintype.card_le_of_embedding a
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.card_prod,Fintype.card_fin] at hj
  have hw := Nat.mul_le_mul_left g hc
  rw [Nat.mul_left_comm] at hw
  omega

end UnitaryQFT.Readout.Lift
