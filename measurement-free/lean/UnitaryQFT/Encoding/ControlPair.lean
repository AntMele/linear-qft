import UnitaryQFT.Encoding.ControlFields

/-! Reversible sign and rejection bits for the actual sparse payload.
All bits in the panel and in the two word vectors are read by wiring.
The index is decoded once for the whole family of auxiliary words. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
variable {J K O : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype O] [DecidableEq O] {a s j n k c : ℕ}

def controlBudget (a s l c : ℕ) :=
  indexCost a s l + (c*185+l*173+5) + (282*a+289) + 230

theorem control_payload {E : Matrix K J ℤ} (h : Network E c) (change : Change J O)
    (s : ℕ) (e : Cell J J K ↪ Fin n × Fin k) :
    Computes (fun z => controlPair (request e (payload (a:=a) E change s) z))
      (controlBudget a s (Fintype.card K) c) := by
  let X := ControlInput J O K a n k s
  obtain ⟨b,hb,he⟩ := sign_circuit h
  have hf := (fields_cost (O:=O) (a:=a) (s:=s) e).seq hb
  have hj : Projection (fun v : X => v.1.2.1) :=
    fun i => .inr ⟨.inl (.inr (.inl i)),fun _ => rfl⟩
  have hl := ((Computes.threshold a s).pre hj).negate
  have hu : Projection (fun v : X => v.1.1.1) :=
    fun i => .inr ⟨.inl (.inl (.inl i)),fun _ => rfl⟩
  have hv : Projection (fun v : X => v.1.1.2) :=
    fun i => .inr ⟨.inl (.inl (.inr i)),fun _ => rfl⟩
  have hc := (Computes.proj hu).conjunction (Computes.proj hv).negate
  have hd := ((Computes.proj hu).conjunction (Computes.proj hv)).conjunction (hl.conjunction hf)
  have hp : Projection (fun z : Bool × Bool => ![z.1,z.2]) := by
    rintro ⟨i,p⟩
    change Fin 2 at i
    fin_cases i
    · exact .inr ⟨.inl p,fun _ => rfl⟩
    · exact .inr ⟨.inr p,fun _ => rfl⟩
  convert ((hc.pair hd).map hp).mono (show _ ≤ controlBudget a s (Fintype.card K) c by
    unfold controlBudget; omega) using 1
  funext v
  let y : Key a n k := (⟨v.1.2.1.val,ZMod.val_lt v.1.2.1⟩,v.1.2.2)
  let x := readTerm e y
  have hh (hj : v.1.2.1.val < s) :
      (payload E change s (some x) v.2).1 = b (fieldsIn O s e v) := by
    let z := leading hj (splitRawShift J O K s v.2).2.2
    have hu : fieldsIn O s e v =
        (bitSet x.2.1,bitSet x.2.2.2.1,bitSet x.2.2.2.2,fun r => bit (z r) 0) := by
      unfold fieldsIn
      rw [selectBits_eq _ _ hj]
      simp [x,y,z,readTerm,bitSet,recover,funext_iff]
    rw [hu]
    apply sign_inj
    rw [he]
    have hj' : x.1.val < s := hj
    simp only [payload,pick,dif_pos hj']
    exact (Classical.choose_spec (sign_unit (plane_dvd E x.2.1)
      x.2.2.2.1 x.2.2.2.2 z)).symm
  by_cases h₁ : v.1.1.1
  · by_cases h₂ : v.1.1.2
    · have hq : request e (payload (a:=a) E change s) v = some (payload E change s (some x) v.2) := by
        simp [request,assignedTerm,interpret,h₁,h₂,x,y]
      rw [hq]
      by_cases hj : v.1.2.1.val < s
      · simp [controlPair,h₁,h₂,hj,hh hj]
      · have hj' : ¬ x.1.val < s := hj
        simp [controlPair,h₁,h₂,hj,payload,pick,hj']
    · simp [request,assignedTerm,interpret,h₁,h₂,controlPair]
  · simp [request,assignedTerm,interpret,h₁,controlPair,payload]

end UnitaryQFT.Encoding.Sparse

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

theorem control_linear {s c l n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hl : l ≤ c*n) :
    controlBudget (Nat.clog 2 s) s l (c*n) ≤ 2000*(c+1)*n*s := by
  have ha : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hp : 2^(Nat.clog 2 s) ≤ 2*s := by
    cases he : Nat.clog 2 s with
    | zero => simp; omega
    | succ a =>
      have hw : ¬ s ≤ 2^a := fun h =>
        (show ¬Nat.clog 2 s ≤ a by omega) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)
      rw [pow_succ']
      omega
  have h₁ := Nat.le_mul_of_pos_left s hn
  have h₂ := Nat.le_mul_of_pos_right (c*n) hs
  have h₃ := Nat.mul_le_mul_right s hl
  unfold controlBudget indexCost
  ring_nf at hl h₁ h₂ h₃ ⊢
  omega

end UnitaryQFT.Encoding.Sparse
