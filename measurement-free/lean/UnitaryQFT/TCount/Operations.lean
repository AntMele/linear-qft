import UnitaryQFT.TCount.Contraction

/-! Free operations are specified in the Heisenberg picture. A fixed
outcome of a Pauli measurement is free, even if its probability is tiny.
No inverse probability enters the T estimate. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open scoped Kronecker

variable {A B C J K L : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype J] [Fintype K] [Fintype L]
  {F : Frame A J} {G : Frame B K} {H : Frame C L} {M N : Op A B} {k : ℕ}

namespace Frame

/-- Zero or a signed Pauli observable. -/
def Signed (F : Frame A J) (P : Sq A) : Prop :=
  P = 0 ∨ ∃ j, P = F.op j ∨ P = -F.op j

/-- The pullback rule for a Clifford isometry. Zero allows fresh
stabilizer ancillas. -/
def Clifford (F : Frame A J) (G : Frame B K) (M : Op A B) : Prop :=
  ∀ j, F.Signed (Mᴴ * G.op j * M)

/-- Measuring a qubit of a Clifford isometry and removing that qubit.
The two tests are precisely the pullbacks of Q ⊗ I and Q ⊗ Z. -/
def Split (F : Frame A J) (G : Frame B K) (M N : Op A B) : Prop :=
  ∀ j, F.Signed (Mᴴ * G.op j * M + Nᴴ * G.op j * N) ∧
       F.Signed (Mᴴ * G.op j * M - Nᴴ * G.op j * N)

theorem Clifford.split (h : Clifford F G M) : Split F G M 0 := by
  intro j
  simpa using h j

theorem Signed.value {P : Sq A} {v : Ket A} (h : Signed F P) (hs : F.Stable v) :
    (ev P v).re = 0 ∨ (ev P v).re = len v ^2 ∨ (ev P v).re = -(len v ^2) := by
  rcases h with rfl | ⟨j,rfl|rfl⟩
  · simp [ev]
  · exact hs j
  · have he : ev (-F.op j) v = -ev (F.op j) v := by simp [ev,neg_mulVec,dotProduct_neg]
    rw [he,Complex.neg_re]
    change -F.r v j = _ ∨ -F.r v j = _ ∨ -F.r v j = _
    rcases hs j with h|h|h <;> simp [h]

private theorem discrete_half {a b p q r : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ q)
    (ht : p+q = 0 ∨ p+q = r ∨ p+q = -r)
    (hd : p-q = 0 ∨ p-q = r ∨ p-q = -r)
    (hs : a+b = 0 ∨ a+b = r ∨ a+b = -r)
    (hm : a-b = 0 ∨ a-b = r ∨ a-b = -r) :
    a = 0 ∨ a = p ∨ a = -p := by
  rw [abs_le] at ha hb
  grind

theorem Split.stable {v : Ket A} (h : Split F G M N) (hs : F.Stable v) :
    G.Stable (M *ᵥ v) := by
  have hp (j) : G.r (M *ᵥ v) j + G.r (N *ᵥ v) j = 0 ∨
      G.r (M *ᵥ v) j + G.r (N *ᵥ v) j = len v ^2 ∨
      G.r (M *ᵥ v) j + G.r (N *ᵥ v) j = -(len v ^2) := by
    simpa only [r,ev_pull,ev_add,Complex.add_re] using (h j).1.value hs
  have hn (j) : G.r (M *ᵥ v) j - G.r (N *ᵥ v) j = 0 ∨
      G.r (M *ᵥ v) j - G.r (N *ᵥ v) j = len v ^2 ∨
      G.r (M *ᵥ v) j - G.r (N *ᵥ v) j = -(len v ^2) := by
    have e (U V : Sq A) : ev (U - V) v = ev U v - ev V v := by simp [ev,sub_mulVec,dotProduct_sub]
    simpa only [r,ev_pull,e,Complex.sub_re] using (h j).2.value hs
  have hp₀ := hp G.ident
  have hn₀ := hn G.ident
  simp only [identity] at hp₀ hn₀
  intro j
  exact discrete_half (G.bound _ j) (G.bound _ j) hp₀ hn₀ (hp j) (hn j)

theorem Signed.tensor {P : Sq A} (h : F.Signed P) (G : Frame B K) (j : K) :
    (F.pair G).Signed (P ⊗ₖ G.op j) := by
  rcases h with rfl | ⟨i,rfl|rfl⟩
  · exact Or.inl (zero_kronecker _)
  · exact Or.inr ⟨(i,j),Or.inl rfl⟩
  · refine Or.inr ⟨(i,j), Or.inr ?_⟩
    ext ⟨x,a⟩ ⟨y,b⟩; simp

theorem Split.lift (h : Split F G M N) (H : Frame C L) :
    (F.pair H).Split (G.pair H) (onLeft M C) (onLeft N C) := by
  rintro ⟨j,l⟩
  have he (U : Op A B) : (onLeft U C)ᴴ * (G.pair H).op (j,l) * onLeft U C =
      (Uᴴ * G.op j * U) ⊗ₖ H.op l := by
    change (U ⊗ₖ (1 : Sq C))ᴴ * (G.op j ⊗ₖ H.op l) * (U ⊗ₖ (1 : Sq C)) = _
    rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      conjTranspose_one,one_mul,mul_one]
  rw [he,he,← add_kronecker]
  refine ⟨(h j).1.tensor H l,?_⟩
  convert (h j).2.tensor H l using 1
  ext ⟨x,a⟩ ⟨y,b⟩; simp [sub_mul]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem commute_fold (M : Op A B) (v : Ket (A × Bool)) :
    M *ᵥ foldBit phase v = foldBit phase (onLeft M Bool *ᵥ v) := by
  have he : foldBit phase v = (fun x => v (x,false)) + phase • (fun x => v (x,true)) := rfl
  rw [he,mulVec_add,mulVec_smul]
  funext i; simp [foldBit,onLeft_mulVec]

theorem Split.prepared {v : Ket A} (h : Split F G M N) (hv : F.Prepared k v) :
    G.Prepared k (M *ᵥ v) := by
  induction hv generalizing B K with
  | start hs => exact Prepared.start (h.stable hs)
  | step _ ih => rw [commute_fold]; exact Prepared.step (ih (h.lift bitFrame))

end Frame

/-- A fixed path. Classical choices select different paths. Scalar factors
allow arbitrary coin biases. In the paid step a Clifford records one
qubit before contraction. This includes T on any wire. -/
inductive Run : {A B J K : Type} → [Fintype A] → [DecidableEq A] → [Fintype J] →
    [Fintype B] → [DecidableEq B] → [Fintype K] →
    Frame A J → Frame B K → ℕ → Op A B → Prop where
  | free {A B J K : Type} [Fintype A] [DecidableEq A] [Fintype J]
      [Fintype B] [DecidableEq B] [Fintype K] {F : Frame A J} {G : Frame B K}
      {M N : Op A B} (h : F.Split G M N) : Run F G 0 M
  | paid {A B J K : Type} [Fintype A] [DecidableEq A] [Fintype J]
      [Fintype B] [DecidableEq B] [Fintype K] {F : Frame A J} {G : Frame B K}
      {M : Op A B} {U : Op A (B × Bool)} (h : F.Clifford (G.pair bitFrame) U)
      (e : ∀ v, M *ᵥ v = foldBit phase (U *ᵥ v)) : Run F G 1 M
  | seq {A B C J K L : Type} [Fintype A] [DecidableEq A] [Fintype J]
      [Fintype B] [DecidableEq B] [Fintype K] [Fintype C] [DecidableEq C] [Fintype L]
      {F : Frame A J} {G : Frame B K} {H : Frame C L} {M : Op A B} {N : Op B C}
      {k l : ℕ} (a : Run F G k M) (b : Run G H l N) : Run F H (k+l) (N*M)
  | coin {A B J K : Type} [Fintype A] [DecidableEq A] [Fintype J]
      [Fintype B] [DecidableEq B] [Fintype K] {F : Frame A J} {G : Frame B K}
      {M : Op A B} {k : ℕ} (a : Run F G k M) (c : ℂ) : Run F G k (c • M)

theorem Run.clifford (h : F.Clifford G M) : Run F G 0 M := .free h.split

theorem Run.map {v : Ket A} {l : ℕ} (h : Run F G k M) (hv : F.Prepared l v) :
    G.Prepared (l+k) (M *ᵥ v) := by
  induction h generalizing l with
  | free h => exact h.prepared hv
  | paid h e => rw [e]; exact Frame.Prepared.step (h.split.prepared hv)
  | seq _ _ ih ih' => rw [← Nat.add_assoc,← mulVec_mulVec]; exact ih' (ih hv)
  | coin _ c ih => rw [smul_mulVec]; exact (ih hv).scale c

theorem Run.prepare {v : Ket A} (h : Run F G k M) (hv : F.Stable v) :
    G.Prepared k (M *ᵥ v) := by
  simpa using h.map (.start hv)

/-- A computational measurement with the measured qubit removed. -/
def takeBit (A : Type) [DecidableEq A] (b : Bool) : Op (A × Bool) A :=
  Matrix.of fun x y => if y = (x,b) then 1 else 0

@[simp] theorem takeBit_action (b : Bool) (v : Ket (A × Bool)) :
    takeBit A b *ᵥ v = fun x => v (x,b) := by
  funext x; simp [takeBit,mulVec,dotProduct]

theorem read_bit (F : Frame A J) (b : Bool) :
    Run (F.pair bitFrame) F 0 (takeBit A b) := by
  have he (c : Bool) (j : J) (x y : A) (a d : Bool) :
      ((takeBit A c)ᴴ * F.op j * takeBit A c) (x,a) (y,d) =
        if a = c ∧ d = c then F.op j x y else 0 := by
    simp [takeBit,Matrix.mul_apply,ite_and]
    split_ifs <;> simp_all
  refine Run.free (N:=takeBit A (!b)) ?_
  intro j
  constructor
  · refine Or.inr ⟨(j,idA),Or.inl ?_⟩
    ext ⟨x,a⟩ ⟨y,d⟩
    change _ = _ * sigma idA a d
    cases b <;> cases a <;> cases d <;> simp [he,sigma]
  · refine Or.inr ⟨(j,zA),?_⟩
    cases b
    · left; ext ⟨x,a⟩ ⟨y,d⟩
      change _ = _ * sigma zA a d
      cases a <;> cases d <;> simp [he,sigma]
    · right; ext ⟨x,a⟩ ⟨y,d⟩
      rw [Matrix.neg_apply,Frame.pair_apply]
      change _ = -(_ * sigma zA a d)
      cases a <;> cases d <;> simp [he,sigma]
