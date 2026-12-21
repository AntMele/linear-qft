import UnitaryQFT.Decoder.Transport
import UnitaryQFT.Decoder.Repeat
import UnitaryQFT.Encoding.Compute

/-! Padding and repetition only change which source wire an encoder
reads. The cost of writing a separate output register is charged
when the computed values are used. -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Encoding

variable {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y]

theorem pad_projection (a : I ↪ J) :
    Projection (fun x => indicator ((support x).map a)) := by
  rintro ⟨j,_⟩
  by_cases hj : ∃ i, a i = j
  · obtain ⟨i,rfl⟩ := hj
    refine .inr ⟨(i,()),fun x => ?_⟩
    simp [indicator,support]
  · refine .inl ⟨false,fun x => ?_⟩
    have h : j ∉ (support x).map a := by
      intro he
      obtain ⟨i,_,hi⟩ := mem_map.mp he
      exact hj ⟨i,hi⟩
    simp [indicator,h]

theorem fast_shorten {k : ℕ} (a : I ↪ J) (C : Code k J Y) {b : ℕ}
    (hc : Computes (fun x => indicator (C.enc (support x))) b) :
    Computes (fun x => indicator ((C.shorten a).enc (support x))) b := by
  simpa only [support_indicator] using hc.pre (pad_projection a)

theorem fast_repetition (I : Type) [Fintype I] [DecidableEq I] {k l : ℕ}
    (hk : 0 < k) (hl : k ≤ 2^l) :
    Computes (fun x => indicator ((Repeat.code I hk hl).enc (support x))) 0 := by
  apply Computes.proj
  rintro ⟨⟨i,j⟩,_⟩
  refine .inr ⟨(i,()),fun x => ?_⟩
  change indicator (Repeat.encode l (support x)) (i,j) = x i
  simp [indicator,Repeat.encode,support]

end UnitaryQFT.Voting
