import UnitaryQFT.Decoder.Parameters
import UnitaryQFT.Decoder.Transport
import UnitaryQFT.Encoding.ControlParity

/-! The first-scale encoder uses nine parities per bucket. Each parity
costs at most five gates per position in the bucket, including cleanup. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Subword Finset Decoder Encoding
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ}

private theorem parity_bit (a b : ZMod 2) :
    decide (a+b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem packed_sum_cost (S : Finset I) (w : I → Partitions.Check 1)
    (r : Location) :
    Computes (fun x : I → Bool =>
      decide (pack (∑ i ∈ S, if x i then w i else 0) r ≠ 0)) (5*S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : pack 0 r = 0 := by cases r <;> rfl
    simpa [h] using (Computes.proj (Projection.const (A := I → Bool) false))
  | @insert i S hi ih =>
    have hp : Projection (fun x : I → Bool => decide (pack (if x i then w i else 0) r ≠ 0)) := by
      have h : pack 0 r = 0 := by cases r <;> rfl
      by_cases hw : pack (w i) r = 0
      · convert Projection.const (A := I → Bool) false using 1
        funext x
        cases x i <;> simp [hw,h]
      · have hx : Projection (fun x : I → Bool => x i) :=
          fun b => .inr ⟨(i,b),fun _ => rfl⟩
        convert hx using 1
        funext x
        cases x i <;> simp [hw,h]
    simp only [sum_insert hi,pack_add,Pi.add_apply,parity_bit,card_insert_of_notMem hi,
      Nat.mul_succ]
    simpa only [zero_add] using Sparse.bit_xor (Computes.proj hp) ih

theorem Partitions.compute_compact (Q : Partitions I) (h : ∀ c i, (Q.bucket 1 c i).card = 256) :
    Computes (fun (x : I → Bool) (r : Location × Q.Rows) =>
      decide (pack (Q.compact (support x) r.2) r.1 ≠ 0)) (405*Fintype.card I) := by
  have hc : Fintype.card Location = 9 := by simp [Location]
  have ht : 405*Fintype.card I = ∑ _ : Location × Q.Rows, 5*256 := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,hc]
    rw [Nat.cast_id]
    have := Q.row_count h
    omega
  rw [ht]
  apply Computes.collect
  rintro ⟨r,c,S,hS⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  simpa only [compact,support,mem_filter,mem_univ,true_and,h] using
    packed_sum_cost (Q.bucket 1 c i) (fun j => (1,Q.addr 1 c j)) r

theorem fast_checks (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      ∃ H : Checks k I R, Computes (fun x => indicator (H.enc (support x)))
        (405 * Fintype.card I) := by
  classical
  letI : Fintype ColorField := Fintype.ofFinite _
  obtain ⟨Q,m,⟨D⟩,sep,hb⟩ := concrete t
  let R := Location × Q.Rows
  let enc := fun (X : Finset (Position t)) (r : R) => pack (Q.compact X r.2) r.1
  let read := fun (y : R → ZMod 2) => Q.read (fun r => unpack (fun i => y (i,r)))
  let dec := fun y Y => Q.decode (D.merge (read y)) Y t
  refine ⟨Position t,R,inferInstance,inferInstance,inferInstance,inferInstance,
    position_count _,?_,⟨fun X => places (enc X),fun Y => dec (fromPlaces Y),?_,?_⟩,?_⟩
  · have hc : Fintype.card Location = 9 := by simp [Location]
    rw [Fintype.card_prod,hc]
    exact Q.row_count (hb 1 ht)
  · intro X E
    rw [← places_add]
    apply congrArg places
    funext r
    simp only [enc,Q.compact_xor,Pi.add_apply,pack_add]
  · intro P hp
    simp only [places_back]
    exact Partitions.first_failure D sep P hp hk hkt
  · unfold indicator
    simp only [places,mem_filter,mem_univ,true_and]
    exact Q.compute_compact (hb 1 ht)

end UnitaryQFT.Voting
