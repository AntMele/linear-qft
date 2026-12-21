import UnitaryQFT.Encoding.ControlParity

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {c j : ℕ}

abbrev Fields (J K : Type) := (J → Bool) × (K → Bool) × (K → Bool) × (K → Bool)

def entryBits (x : Fields K K) (i : K) :=
  (x.2.1 i && !x.2.2.1 i) ^^ (x.1 i && (!x.2.2.1 i && x.2.2.2 i))

theorem entry_cost (i : K) : Computes (fun x : Fields K K => entryBits x i) 168 := by
  have ha : Projection (fun x : Fields K K => x.1 i) :=
    fun p => .inr ⟨.inl (i,p),fun _ => rfl⟩
  have hb : Projection (fun x : Fields K K => x.2.1 i) :=
    fun p => .inr ⟨.inr (.inl (i,p)),fun _ => rfl⟩
  have hc : Projection (fun x : Fields K K => x.2.2.1 i) :=
    fun p => .inr ⟨.inr (.inr (.inl (i,p))),fun _ => rfl⟩
  have hd : Projection (fun x : Fields K K => x.2.2.2 i) :=
    fun p => .inr ⟨.inr (.inr (.inr (i,p))),fun _ => rfl⟩
  have hu := (Computes.proj hc).negate
  exact bit_xor ((Computes.proj hb).conjunction hu)
    ((Computes.proj ha).conjunction (hu.conjunction (Computes.proj hd)))

theorem entry_sign (E : Matrix K J ℤ) (S : Finset J) (U I : Finset K)
    (z : V K (j+1)) :
    signedTerm (E *ᵥ plane j S) U I z =
      -(∏ i, sign (entryBits (binaryOutput E (bitSet S),bitSet U,bitSet I,
        fun r => bit (z r) 0) i)) := by
  have he (i : K) :
      sign (entryBits (binaryOutput E (bitSet S),bitSet U,bitSet I,
        fun r => bit (z r) 0) i) =
      (if i ∈ U \ I then (-1:ℂ) else 1) *
        factor ((E *ᵥ plane j S) i) (forceZero I z i) := by
    rw [entryBits,sign_xor,plane_mul,factor_bit]
    by_cases hi : i ∈ I
    · simp [binaryOutput,activeSet_bits,bitSet,supp,forceZero,hi,bit,sign]
    · by_cases hu : i ∈ U <;> simp [binaryOutput,activeSet_bits,bitSet,supp,forceZero,hi,hu,sign]
  simp_rw [he]
  rw [prod_mul_distrib]
  simp [prod_ite,signedTerm,pow_add]
  left; congr 2; ext; simp

theorem sign_circuit {E : Matrix K J ℤ} (h : Network E c) :
    ∃ b : Fields J K → Bool, Computes b (c*185+Fintype.card K*173+5) ∧
      ∀ (j : ℕ) S U I (z : V K (j+1)),
        sign (b (bitSet S,bitSet U,bitSet I,fun r => bit (z r) 0)) =
          signedTerm (E *ᵥ plane j S) U I z := by
  obtain ⟨p,hp,he⟩ := parity_compute (K := K) (f := entryBits) entry_cost
  have hx := ((compute_binaryOutput h).pre (Projection.fst (B := (K → Bool) × (K → Bool) × (K → Bool)))).pair
    (Computes.proj Projection.snd)
  refine ⟨_,(hx.seq hp).negate,?_⟩
  intro j S U I z
  rw [entry_sign,← he]
  generalize p _ = w
  cases w <;> simp [sign]

end UnitaryQFT.Encoding.Sparse
