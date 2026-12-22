import UnitaryQFT.TCount.Gates

/-! Spectator wires can be carried through any fixed history. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open scoped Kronecker

variable {A B C J K L : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype J] [Fintype K] [Fintype L]
  {F : Frame A J} {G : Frame B K} {H : Frame C L} {M : Op A B} {k : ℕ}

theorem Frame.Clifford.lift (h : F.Clifford G M) (H : Frame C L) :
    (F.pair H).Clifford (G.pair H) (onLeft M C) := by
  rintro ⟨j,l⟩
  have hh := (h.split.lift H (M:=M)) (j,l)
  have he : onLeft (0:Op A B) C = 0 := zero_kronecker _
  simpa [he] using hh.1

theorem Frame.Clifford.seq {N : Op B C} (h : F.Clifford G M) (g : G.Clifford H N) :
    F.Clifford H (N*M) := by
  intro j
  rw [conjTranspose_mul,Matrix.mul_assoc Mᴴ Nᴴ,← Matrix.mul_assoc _ N M,
    Matrix.mul_assoc Mᴴ _ N]
  rcases g j with hz|⟨i,hi|hi⟩
  · rw [hz]; exact Or.inl (by simp)
  · rw [hi]; exact h i
  · rw [hi,Matrix.mul_neg,Matrix.neg_mul]
    rcases h i with hz|⟨l,hl|hl⟩
    · exact Or.inl (by rw [hz,neg_zero])
    · exact Or.inr ⟨l, Or.inr (by rw [hl])⟩
    · exact Or.inr ⟨l, Or.inl (by rw [hl,neg_neg])⟩

omit [Fintype A] [DecidableEq A] in
theorem perm_pull (e : A ≃ B) (P : Sq B) (x y : A) :
    ((perm e)ᴴ * P * perm e) x y = P (e x) (e y) := by
  simp [perm,Matrix.mul_apply,apply_ite (conj : ℂ → ℂ)]

theorem relabel {e : A ≃ B} (h : ∀ j, ∃ i, ∀ x y, G.op j (e x) (e y) = F.op i x y) :
    F.Clifford G (perm e) := by
  intro j; obtain ⟨i,hi⟩ := h j
  exact Or.inr ⟨i,Or.inl (Matrix.ext fun x y => (perm_pull _ _ _ _).trans (hi x y))⟩

def exchange (B C : Type) : (B × Bool) × C ≃ (B × C) × Bool :=
  ((Equiv.prodAssoc B Bool C).trans
    (Equiv.prodCongr (Equiv.refl B) (Equiv.prodComm _ _))).trans (Equiv.prodAssoc _ _ _).symm

theorem exchange_free (G : Frame B K) (H : Frame C L) :
    ((G.pair bitFrame).pair H).Clifford ((G.pair H).pair bitFrame) (perm (exchange B C)) := by
  apply relabel
  rintro ⟨⟨j,l⟩,i⟩
  refine ⟨((j,i),l),?_⟩
  rintro ⟨⟨x,a⟩,u⟩ ⟨⟨y,b⟩,v⟩
  change G.op j x y * H.op l u v * bitFrame.op i a b =
    G.op j x y * bitFrame.op i a b * H.op l u v
  ring

theorem Run.lift (h : Run F G k M) (H : Frame C L) :
    Run (F.pair H) (G.pair H) k (onLeft M C) := by
  induction h with
  | free h => exact .free (h.lift H)
  | @paid A B J K _ _ _ _ _ _ F G M U h e =>
    apply Run.paid ((h.lift H).seq (exchange_free G H))
    intro v; funext ⟨x,y⟩
    rw [onLeft_mulVec,e,foldBit,foldBit,← mulVec_mulVec,perm_apply,perm_apply]
    change _ = (onLeft U C *ᵥ v) ((x,false),y) +
      phase * (onLeft U C *ᵥ v) ((x,true),y)
    rw [onLeft_mulVec,onLeft_mulVec]
  | seq _ _ ih ih' =>
    convert ih.seq ih' using 1
    unfold onLeft Matrix.kronecker
    rw [← mul_kronecker_mul,Matrix.one_mul]
  | coin _ c ih =>
    convert ih.coin c using 1
    ext ⟨x,a⟩ ⟨y,b⟩
    simp [onLeft_apply]
