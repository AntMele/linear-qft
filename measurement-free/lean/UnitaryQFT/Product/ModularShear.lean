import UnitaryQFT.Product.ModularLayers

/-! The two shears at one node of the recursive substitution. The
composite matrix is never formed. The same shift tables handle both
orientations, by reversing each matching. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding
open scoped Classical
variable {M p s r g h b : ℕ} [NeZero M] {I K J C : Type}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

omit [NeZero M] [DecidableEq I] [DecidableEq K] [Fintype I] [Fintype K] [DecidableEq J] in
theorem col_vec (D : Matrix J I (ZMod M)) (E : Matrix J K (ZMod M))
    (x : Grid M J) : (cols D E)ᵀ *ᵥ x = Sum.elim (Dᵀ *ᵥ x) (Eᵀ *ᵥ x) := by
  rw [cols,transpose_transpose,joinRows_mulVec]

omit [NeZero M] in
theorem left_vec (D E : Matrix I K (ZMod M)) (H : Matrix I I (ZMod M))
    (x : Grid M K) (z : Grid M (I ⊕ I)) :
    let w := z ∘ Sum.inl
    (Shear.pair D E H).Uᵀ *ᵥ x + (Shear.pair D E H).Aᵀ *ᵥ z =
      Sum.elim (x+Eᵀ *ᵥ w) (Sum.elim (D *ᵥ x + Hᵀ *ᵥ w) w) := by
  simp only [Shear.pair,Shear.first,join_vec,col_vec,transpose_transpose,transpose_one,
    transpose_zero,zero_mulVec,one_mulVec,add_zero]
  funext i
  rcases i with _|_|_ <;> simp

omit [NeZero M] in
theorem right_vec (D E : Matrix I K (ZMod M)) (H : Matrix I I (ZMod M))
    (x : Grid M K) (z : Grid M (I ⊕ I)) :
    let w := z ∘ Sum.inr
    (Shear.pair D E H).Vᵀ *ᵥ x + (Shear.pair D E H).Bᵀ *ᵥ z =
      Sum.elim (x-Dᵀ *ᵥ w) (Sum.elim w (E *ᵥ (Dᵀ *ᵥ w - x) - H *ᵥ w)) := by
  simp only [Shear.pair,Shear.second,join_vec,col_vec,transpose_transpose,transpose_one,
    transpose_zero,transpose_neg,transpose_mul,transpose_sub,zero_mulVec,one_mulVec,
    zero_add,neg_mulVec,sub_mulVec,mulVec_sub,← mulVec_mulVec]
  funext i
  rcases i with _|_|_ <;> simp [sub_eq_add_neg]
  abel

def budget (p g i k : ℕ) := 4*g + (i+k)*(6*N p + 3*S p + A p)

set_option maxHeartbeats 600000 in
theorem shear (hp : M+1 = 2^p) (D E : Matrix I K (ZMod M)) (H : Matrix I I (ZMod M))
    (hd : Apply p D g) (he : Apply p E g) (hd' : Apply p Dᵀ g) (he' : Apply p Eᵀ g)
    (hh : Apply p H g) (hh' : Apply p Hᵀ g) :
    Fast p (Shear.pair D E H) (budget p g (Fintype.card I) (Fintype.card K)) := by
  let T := In p K (I ⊕ I)
  have hx : Computes (fun z : T => enc p (dec M z.1)) (Fintype.card K*N p) :=
    (normalize hp K).pre Projection.fst
  constructor
  · have hw : Computes (fun z : T => enc p (dec M z.2 ∘ Sum.inl)) (Fintype.card I*N p) :=
      (normalize hp I).pre ((pull_proj _).comp Projection.snd)
    have hq := vector_add hp hx (he'.use hp hw)
    have hy := vector_add hp (hd.use hp hx) (hh'.use hp hw)
    unfold use
    simp only [left_vec]
    exact (glue hq (glue hy hw)).mono (by unfold budget A N S;ring_nf;omega)
  · have hw : Computes (fun z : T => enc p (dec M z.2 ∘ Sum.inr)) (Fintype.card I*N p) :=
      (normalize hp I).pre ((pull_proj _).comp Projection.snd)
    have hq := vector_sub hp hx (hd'.use hp hw)
    have hy := vector_sub hp (he.use hp (vector_sub hp (hd'.use hp hw) hx)) (hh.use hp hw)
    unfold use
    simp only [right_vec]
    exact (glue hq (glue hw hy)).mono (by unfold budget A N S;ring_nf;omega)

def costPerBlock (p b c : ℕ) :=
  b^2 * term p c + 4*(b*term p c+A p)

def price (p b c : ℕ) :=
  4*costPerBlock p b c + 5*(6*N p+3*S p+A p)

theorem one [NeZero p] (hp : M+1 = 2^p) (G : Net p b I C) :
    Fast p (G.test M) (Fintype.card (I × C)*price p b (Fintype.card C)) := by
  let k := Fintype.card (I × C)*costPerBlock p b (Fintype.card C)
  have hd (G : Net p b I C) : Apply p (G.part (M:=M) 0) k :=
    Computes.mono (part_apply hp G 0) (by
      simp only [degree,Fin.cases_zero,k,costPerBlock];gcongr;omega)
  have hs (G : Net p b I C) : Apply p (G.small (M:=M)) k :=
    Computes.mono (small_apply hp G) (by unfold k costPerBlock;gcongr;omega)
  have ht (G : Net p b I C) : Apply p (G.small (M:=M))ᵀ k :=
    Computes.mono (small_transpose hp G) (by
      rw [Fintype.card_prod (α:=Fin 4),Fintype.card_fin];unfold k costPerBlock;ring_nf;omega)
  have hu := hd G.rev
  rw [G.rev_part] at hu
  exact (shear hp _ _ _ (hs G.rev) (hs G) (ht G.rev) (ht G) (hd G) hu).mono (by
    rw [Fintype.card_prod (α:=Fin 4),Fintype.card_fin];unfold k budget price;ring_nf;omega)

end UnitaryQFT.Product.Cyclic.Modular
