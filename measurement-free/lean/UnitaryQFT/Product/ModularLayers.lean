import UnitaryQFT.Product.ModularPort

/-! Composition rules for the two arithmetic outputs of a cyclic test.
The right child is computed first, and the left child uses the resulting
words together with the untouched part of the seed. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding
open scoped Classical
variable {M p s r g h b : ℕ} [NeZero M] {I K J C O L : Type}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L]
  {X : Type} [Reg X]

abbrev In (p : ℕ) (K J : Type) := W p K × W p J

def use (p : ℕ) (U : Matrix K I (ZMod M)) (D : Matrix J I (ZMod M)) (g : ℕ) :=
  Computes (fun z : In p K J =>
    enc p (Uᵀ *ᵥ dec M z.1 + Dᵀ *ᵥ dec M z.2)) g

def Fast (p : ℕ) (F : Check M I K J) (g : ℕ) :=
  use p F.U F.A g ∧ use p F.V F.B g

omit [NeZero M] in
theorem Fast.mono {f : Check M I K J} (hf : Fast p f g) (he : g ≤ h) :
    Fast p f h := ⟨Computes.mono hf.1 he,Computes.mono hf.2 he⟩

omit [NeZero M] in
theorem glue {f : X → Grid M I} {d : X → Grid M K}
    (hf : Computes (fun z => enc p (f z)) g)
    (hd : Computes (fun z => enc p (d z)) h) :
    Computes (fun z => enc p (Sum.elim (f z) (d z))) (g+h) := by
  have hw : Projection (fun z : W p I × W p K => Sum.elim z.1 z.2) := by
    rintro ⟨i|j,v⟩
    · exact .inr ⟨Sum.inl (i,v),fun _ => rfl⟩
    · exact .inr ⟨Sum.inr (j,v),fun _ => rfl⟩
  convert (hf.pair hd).map hw using 1
  funext z i
  cases i <;> rfl

omit [NeZero M] [Fintype I] [DecidableEq I] [DecidableEq K] [DecidableEq J] in
theorem join_vec (U : Matrix J I (ZMod M)) (V : Matrix K I (ZMod M))
    (x : Grid M (J ⊕ K)) :
    (joinRows U V)ᵀ *ᵥ x = Uᵀ *ᵥ (x ∘ Sum.inl) + Vᵀ *ᵥ (x ∘ Sum.inr) := by
  ext i
  simp [mulVec,joinRows,dotProduct,Fintype.sum_sum_type]

theorem composed (hp : M+1 = 2^p) {U : Matrix K I (ZMod M)} {D : Matrix J I (ZMod M)}
    {V : Matrix C K (ZMod M)} {E : Matrix O K (ZMod M)}
    (hu : use p U D g) (hv : use p V E h) :
    use p (V*U) (joinRows D (E*U)) (h+0+g) := by
  have ha : Projection (fun z : In p C (J ⊕ O) => (z.1,z.2 ∘ Sum.inr)) :=
    projPair Projection.fst ((pull_proj _).comp Projection.snd)
  have hb : Projection (fun z : In p C (J ⊕ O) => z.2 ∘ Sum.inl) :=
    (pull_proj _).comp Projection.snd
  unfold use at *
  convert (((hv.pre ha).pair (Computes.proj hb)).seq hu) using 1
  funext z
  rw [join_vec,transpose_mul,transpose_mul,dec_enc hp,← mulVec_mulVec,← mulVec_mulVec,mulVec_add]
  rw [add_right_comm,add_assoc]
  rfl

theorem Fast.thenCheck (hp : M+1 = 2^p)
    {f : Check M I K J} {d : Check M K C O} (hf : Fast p f g) (hd : Fast p d h) :
    Fast p (f.thenCheck d) (h+g) :=
  ⟨composed hp hf.1 hd.1,composed hp hf.2 hd.2⟩

omit [NeZero M] in
theorem reserve_use (hp : M+1 = 2^p) {U : Matrix K I (ZMod M)} {D : Matrix J I (ZMod M)}
    (hu : use p U D g) :
    use p (fromBlocks (1:Matrix C C (ZMod M)) 0 0 U) (outside C D)
      (Fintype.card C*N p+g) := by
  have ha : Projection (fun z : In p (C ⊕ K) J => z.1 ∘ Sum.inl) :=
    (pull_proj _).comp Projection.fst
  have hb : Projection (fun z : In p (C ⊕ K) J => (z.1 ∘ Sum.inr,z.2)) :=
    projPair ((pull_proj _).comp Projection.fst) Projection.snd
  unfold use at *
  convert glue ((normalize hp C).pre ha) (hu.pre hb) using 1
  funext z i
  rw [fromBlocks_transpose,transpose_zero,transpose_zero,transpose_one,Check.reserve_vec]
  cases i <;> simp [enc,dec,outside,mulVec,dotProduct]

omit [NeZero M] in
theorem Fast.reserve (hp : M+1 = 2^p) (C : Type) [Fintype C] [DecidableEq C]
    {f : Check M I K J} (hf : Fast p f g) :
    Fast p (f.reserve C) (Fintype.card C*N p+g) :=
  ⟨reserve_use hp hf.1,reserve_use hp hf.2⟩

omit [NeZero M] in
theorem relabel_use (e : L ≃ I) (o : C ≃ K) (j : O ≃ J)
    {U : Matrix K I (ZMod M)} {D : Matrix J I (ZMod M)} (hu : use p U D g) :
    use p (U.submatrix o e) (D.submatrix j e) g := by
  have ha : Projection (fun z : In p C O => (z.1 ∘ o.symm,z.2 ∘ j.symm)) :=
    projPair ((pull_proj _).comp Projection.fst) ((pull_proj _).comp Projection.snd)
  unfold use at *
  convert (hu.pre ha).map (pull_proj e) using 1
  funext z
  rw [transpose_submatrix,transpose_submatrix,submatrix_mulVec_equiv,submatrix_mulVec_equiv]
  rfl

omit [NeZero M] in
theorem Fast.relabel (e : L ≃ I) (o : C ≃ K) (j : O ≃ J)
    {f : Check M I K J} (hf : Fast p f g) :
    Fast p (f.relabel e o j) g :=
  ⟨relabel_use e o j hf.1,relabel_use e o j hf.2⟩

end UnitaryQFT.Product.Cyclic.Modular
