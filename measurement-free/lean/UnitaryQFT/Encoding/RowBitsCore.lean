import UnitaryQFT.Encoding.GroupBitsValidity
import UnitaryQFT.Encoding.Rows

/-!
The binary encoder is the word circuit at width one. The support of
its output is routed by the prescribed map, taking one OR over each
fiber. The fibers are disjoint, so all these tests together cost a
linear number of gates even for a noninjective map.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse

variable {X I J : Type} [Reg X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : ℕ}

theorem Computes.collect {f : X → I → Bool} (g : I → ℕ)
    (hf : ∀ i, Computes (fun x => f x i) (g i)) :
    Computes f (∑ i, g i) := by
  have aux (S : Finset I) :
      Computes (fun x i => if i ∈ S then f x i else false) (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (Computes.proj (Projection.const (A := X) (fun _ : I => false)))
    | @insert i S hi ih =>
      let patch := fun (z : (I → Bool) × Bool) (j : I) => if j = i then z.2 else z.1 j
      have hw : Projection patch := by
        rintro ⟨j,l⟩
        by_cases hj : j = i
        · exact .inr ⟨Sum.inr l,fun x => by simp [patch,hj]⟩
        · exact .inr ⟨Sum.inl (j,l),fun x => by simp [patch,hj]⟩
      rw [sum_insert hi,Nat.add_comm]
      convert (ih.pair (hf i)).map hw using 1
      funext x j
      by_cases hj : j = i <;> simp [patch,hj]
  simpa using aux univ

def activeSet (x : I → Bool) := univ.filter fun i => x i = true

theorem bits_activeSet (x : I → Bool) : bitSet (activeSet x) = x := by
  funext i; simp [activeSet,bitSet]

theorem activeSet_bits (S : Finset I) : activeSet (bitSet S) = S := by
  ext i; simp [activeSet,bitSet]

def imageBits (p : I → J) (x : I → Bool) := bitSet ((activeSet x).image p)

theorem compute_imageBits (p : I → J) :
    Computes (imageBits p) (Fintype.card I*56 + Fintype.card J*5) := by
  have hu (j : J) : Computes (fun x => imageBits p x j)
      (Fintype.card {i // p i = j} * 56 + 5) := by
    have hp (i : {i // p i = j}) : Projection (fun x : I → Bool => x i.1) :=
      fun t => .inr ⟨(i.1,t),fun _ => rfl⟩
    have ht := (Computes.every (f:=fun x : I → Bool => fun i : {i // p i = j} => !(x i.1))
      (fun i => (Computes.proj (hp i)).negate)).negate
    convert ht using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [imageBits,activeSet,bitSet,and_comm]
  have hc := Computes.collect (f:=imageBits p) _ hu
  rw [sum_add_distrib,← sum_mul,← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv p),sum_const,card_univ,smul_eq_mul] at hc
  exact hc

def binaryOutput (A : Matrix J I ℤ) (x : I → Bool) :=
  bitSet (supp 1 (A *ᵥ plane 0 (activeSet x)))

private theorem bool_one (b : Bool) : bit (if b then (1:Word 1) else 0) 0 = b := by
  cases b <;> decide

private theorem parity (a : ℤ) : bit (a : Word 1) 0 = decide (¬ (2:ℤ) ∣ a) := by
  have hd : ((a : Word 1) = 0) ↔ (2:ℤ) ∣ a := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  have hv : (a : Word 1).val < 2 := ZMod.val_lt _
  rw [bit,Nat.testBit_zero,Nat.mod_eq_of_lt hv]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← hd,← ZMod.val_eq_zero]
  omega

theorem compute_binaryOutput {A : Matrix J I ℤ} (h : Network A c) :
    Computes (binaryOutput A) (c*185) := by
  have hi : Projection (fun x : I → Bool => reduce 1 (plane 0 (activeSet x))) := by
    rintro ⟨i,j⟩
    change Fin 1 at j
    refine .inr ⟨(i,()),fun x => ?_⟩
    rw [at_array,at_word,show j = 0 from Subsingleton.elim _ _]
    simpa [reduce,plane,activeSet,apply_ite (Int.cast : ℤ → Word 1)] using bool_one (x i)
  have ho : Projection (fun z : V J 1 => fun j => bit (z j) 0) :=
    fun p => .inr ⟨(p.1, (0:Fin 1)), fun _ => rfl⟩
  convert ((network h 1).pre hi).map ho using 1
  funext x j
  rw [← apply_reduce,reduce,parity]
  simp [binaryOutput,bitSet,supp]

end UnitaryQFT.Encoding
