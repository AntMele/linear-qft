import UnitaryQFT.Encoding.RowBitsCore

/-!
Select the first nonempty group, then route the output of its binary
encoder to the second half of the next group. We can evaluate the three
encoders independently and mask their outputs with the three selection
bits. This also implements the convention on the empty support.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse

variable {R O : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype O] [DecidableEq O] {c : ℕ}

private def chooseGroup (v : Fin 3 → Bool) (i : Fin 3) : Bool :=
  if i = 0 then v 0 else if i = 1 then !v 0 && v 1 else !v 0 && !v 1

private theorem choose_cost : Computes chooseGroup (3*61) := by
  have hp (i : Fin 3) : Projection (fun x : Fin 3 → Bool => x i) :=
    fun t => .inr ⟨(i,t),fun _ => rfl⟩
  have h₀ := Computes.proj (hp 0)
  have h₁ := Computes.proj (hp 1)
  have h (i : Fin 3) : Computes (fun x => chooseGroup x i) 61 := by
    fin_cases i
    · exact h₀.mono (by decide)
    · exact (h₀.negate.conjunction h₁).mono (by decide)
    · exact h₀.negate.conjunction h₁.negate
  exact Computes.assemble (f:=chooseGroup) h

def groupBits (x : Groups R → Bool) := chooseGroup (imageBits Prod.fst x)

omit [Nonempty R] in
theorem groupBits_cost : Computes (groupBits (R:=R)) (Fintype.card (Groups R)*56+198) :=
  (compute_imageBits Prod.fst).seq choose_cost |>.mono (by rw [Fintype.card_fin])

omit [Nonempty R] in
theorem groupBits_eq (S : Finset (Groups R)) (i : Fin 3) :
    groupBits (bitSet S) i = decide (i = firstGroup S) := by
  have he (j : Fin 3) :
      imageBits Prod.fst (bitSet S) j = true ↔ ∃ v, (j,v) ∈ S := by
    simp [imageBits,activeSet_bits,bitSet,mem_image]
  unfold groupBits chooseGroup firstGroup
  simp only [← he]
  fin_cases i <;> cases imageBits Prod.fst (bitSet S) 0 <;>
    cases imageBits Prod.fst (bitSet S) 1 <;> decide

def candidates (A : Matrix O (Group R) ℤ) (x : Groups R → Bool) (i : Fin 3) :=
  imageBits (cyclic R O) (binaryOutput A (fun v => x (i,v)))

theorem candidates_cost {A : Matrix O (Group R) ℤ} (h : Network A c) :
    Computes (candidates A) (3*(c*185+(Fintype.card O*56+Fintype.card R*5))) := by
  have hp (i : Fin 3) : Projection (fun x : Groups R → Bool => fun v => x (i,v)) :=
    fun z => .inr ⟨((i,z.1),z.2),fun _ => rfl⟩
  exact Computes.assemble (f:=candidates A) fun i =>
    ((compute_binaryOutput h).pre (hp i)).seq (compute_imageBits (cyclic R O))

theorem candidates_eq (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) :
    candidates A (bitSet S) (firstGroup S) = bitSet ((hits A S).image (cyclic R O)) := by
  have he : plane 0 (activeSet (fun v => bitSet S (firstGroup S,v))) =
      fun v => plane 0 S (firstGroup S,v) := by
    funext v
    simp [plane,activeSet,bitSet]
  unfold candidates imageBits binaryOutput
  rw [activeSet_bits,he]
  rfl

private def sendBits (z : (Fin 3 → Bool) × (Fin 3 → R → Bool)) (j : Groups R) : Bool :=
  if j.2.1 then z.1 (j.1-1) && z.2 (j.1-1) j.2.2 else false

omit [Nonempty R] in
private theorem send_cost : Computes (sendBits (R:=R)) (Fintype.card (Groups R)*51) := by
  apply Computes.assemble
  intro j
  have hx : Projection (fun z : (Fin 3 → Bool) × (Fin 3 → R → Bool) => z.1 (j.1-1)) :=
    fun p => .inr ⟨Sum.inl (j.1-1,p),fun _ => rfl⟩
  have hy : Projection (fun z : (Fin 3 → Bool) × (Fin 3 → R → Bool) => z.2 (j.1-1) j.2.2) :=
    fun p => .inr ⟨Sum.inr (j.1-1,j.2.2,p),fun _ => rfl⟩
  by_cases h : j.2.1
  · simpa only [sendBits,h,if_true] using (Computes.proj hx).conjunction (Computes.proj hy)
  · simpa only [sendBits,h,if_false] using
      (Computes.proj (Projection.const (A := (Fin 3 → Bool) × (Fin 3 → R → Bool))
        false)).mono (by decide : 0 ≤ 51)

def rowBits (A : Matrix O (Group R) ℤ) (x : Groups R → Bool) :=
  sendBits (groupBits x,candidates A x)

theorem rowBits_eq (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) :
    rowBits A (bitSet S) = bitSet (occupied A S) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [rowBits,sendBits,groupBits_eq,occupied]
  generalize he : firstGroup S = i
  have hh := candidates_eq A S
  rw [he] at hh
  rcases j with ⟨j,b,v⟩
  simp only [bitSet,decide_eq_true_eq,mem_image,nextRow,Prod.mk.injEq]
  by_cases h : j-1 = i
  · have hj : i+1 = j := by rw [← h,sub_add_cancel]
    simp [h,hh,bitSet,hj,and_comm]
  · have hj : i+1 ≠ j := fun hj => h (by rw [← hj,add_sub_cancel_right])
    simp [h,hj]

def rowBudget (R O : Type) [Fintype R] [Fintype O] (c : ℕ) :=
  700*(Fintype.card (Groups R)+Fintype.card O+c+1)

theorem compute_rowBits {A : Matrix O (Group R) ℤ} (h : Network A c) :
    Computes (rowBits A) (rowBudget R O c) := by
  apply ((groupBits_cost.pair (candidates_cost h)).seq send_cost).mono
  simp only [rowBudget,Groups,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem rowBits_gates {A : Matrix O (Group R) ℤ} (h : Network A c) :
    let b := rowBudget R O c + Fintype.card (Groups R)
    Reversible 3 (write (rowBits A)) b b := by
  simpa only [width_array,width_bool,mul_one,Nat.add_comm] using copy_compute (compute_rowBits h)

end UnitaryQFT.Encoding
