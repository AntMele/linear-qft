import UnitaryQFT.Encoding.GroupBitsLogic
import UnitaryQFT.Encoding.Sparse

/-!
Physical decoding of the groups in Appendix J. Each group consists of
a flag and k literal bits. An unset flag suppresses the literal. A set
flag with an all-zero literal makes the entire string invalid.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset

variable {n k : ℕ}

private theorem flag_proj (i : Fin n) : Projection (fun b : Flags n k => (b i).1) :=
  fun j => .inr ⟨(i, Sum.inl j), fun _ => rfl⟩

private theorem literal_proj (i : Fin n) (j : Fin k) :
    Projection (fun b : Flags n k => (b i).2 j) :=
  fun t => .inr ⟨(i, Sum.inr (j,t)), fun _ => rfl⟩

/-- XOR each enabled bit into its output slot. The two clean scratch
qubits of the Toffoli construction can be reused throughout. -/
theorem readGroups_gates (n k : ℕ) :
    Reversible 3 (write (readGroups (n:=n) (k:=k))) (25*n*k) 2 := by
  have he : width (Panel n k)*25 = 25*n*k := by simp [Panel,Bits]; ring
  rw [← he]
  apply and_subset
  rintro ⟨i,j,t⟩
  refine ⟨_,_,flag_proj i,literal_proj i j,fun b => ?_⟩
  cases h : (b i).1 <;> simp [readGroups,literal,h,blank]

theorem compute_groups (n k : ℕ) :
    Computes (readGroups (n:=n) (k:=k)) (n*(k*51)) := by
  suffices hh : ∀ i, ∀ j, Computes (fun b : Flags n k => readGroups b i j) 51 by
    have hc := Computes.assemble (f:=readGroups (n:=n) (k:=k))
      (fun i => Computes.assemble (f:=fun b : Flags n k => readGroups b i) (hh i))
    simpa using hc
  intro i j
  convert (Computes.proj (flag_proj (k:=k) i)).conjunction
    (Computes.proj (literal_proj i j)) using 1
  funext b
  cases h : (b i).1 <;> simp [readGroups,literal,h,blank]

theorem compute_flag (k : ℕ) : Computes (validFlag (k:=k)) (k*56+56) := by
  have hz : Computes (fun q : Bool × Bits k => decide (∀ i, (!(q.2 i)) = true)) (k*56) := by
    have hh (i : Fin k) : Projection (fun q : Bool × Bits k => q.2 i) :=
      fun t => .inr ⟨Sum.inr (i,t),fun _ => rfl⟩
    simpa using Computes.every (f := fun q : Bool × Bits k => fun i => !(q.2 i))
      (fun i => (Computes.proj (hh i)).negate)
  have he := ((Computes.proj Projection.fst).conjunction hz).negate
  convert he using 1
  · funext q
    apply Bool.eq_iff_iff.mpr
    cases h : q.1 <;> simp [validFlag, h, blank,funext_iff]
  · omega

/-- The reduction is over all groups, including the empty family. -/
theorem compute_clean (n k : ℕ) :
    Computes (fun b : Flags n k => decide (clean b)) (n*(56*k+107)) := by
  have hi (i : Fin n) : Projection (fun b : Flags n k => b i) :=
    fun t => .inr ⟨(i,t),fun _ => rfl⟩
  have hc := Computes.every (f := fun b : Flags n k => fun i => validFlag (b i))
    (fun i => (compute_flag k).pre (hi i))
  rw [Fintype.card_fin,show k*56+56+51 = 56*k+107 by omega] at hc
  convert hc using 1
  funext b
  apply Bool.eq_iff_iff.mpr
  simp [clean]

def unpack (b : Flags n k) : Panel n k × Bool := (readGroups b,decide (clean b))

theorem compute_unpack (n k : ℕ) : Computes (unpack (n:=n) (k:=k)) (107*n*(k+1)) :=
  ((compute_groups n k).pair (compute_clean n k)).mono (by nlinarith)

/-- An exact reversible gate bound including uncomputation, writing
both the decoded panel and its validity bit into arbitrary targets. -/
theorem unpack_gates (n k : ℕ) :
    Reversible 3 (write (unpack (n:=n) (k:=k))) (108*n*(k+1)+1) (108*n*(k+1)+1) := by
  have hc : Reversible 3 (write (unpack (n:=n) (k:=k)))
      (width (Panel n k × Bool) + 107*n*(k+1)) (width (Panel n k × Bool) + 107*n*(k+1)) :=
    copy_compute (compute_unpack n k)
  have hw : width (Panel n k × Bool) = n*k+1 := by simp [Panel,Bits]
  rw [hw] at hc
  exact hc.mono (by nlinarith) (by nlinarith)

theorem unpack_zero (b : Flags n k) :
    write unpack (b,zeros (Panel n k × Bool)) = (b,readGroups b,decide (clean b)) :=
  write_zero _ _

end UnitaryQFT.Encoding.Sparse
