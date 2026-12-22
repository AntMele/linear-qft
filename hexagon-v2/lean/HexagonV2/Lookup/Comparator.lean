import HexagonV2.Lookup.Mux

/-!
# A parallel comparison layer

A layer compares entries in opposite halves. We keep the original
records on ties. The occupied positions in the next layer depend only
on which positions were occupied before the layer.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Cell (A : Type) := Bool × A
abbrev Table (A : Type) (n : ℕ) := Fin n → Cell A

def Same (x y : Table A n) := ∀ i, (x i).1 = (y i).1

def LastBlank (key : Cell A → Word q) :=
  ∀ x y : Cell A, x.1 = true → y.1 = false → (key x).val < (key y).val

def cut (A : Type) (n : ℕ) : (Fin (n+n) → A) ≃ (Fin n → A) × (Fin n → A) where
  toFun x := (x ∘ L,x ∘ R)
  invFun x := splice x.1 x.2
  left_inv x := by
    funext j
    rcases sides j with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp
  right_inv x := by
    ext i <;> simp

theorem cut_layout (A : Type) [Reg A] (n : ℕ) : Wiring (cut A n) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ⟨(L i,j),fun _ => rfl⟩
  · exact ⟨(R i,j),fun _ => rfl⟩

def cmp (key : A → Word q) (z : A × A) : A × A :=
  if (key z.2).val < (key z.1).val then (z.2,z.1) else z

theorem cmp_cost :
    ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {q u b : ℕ}
      (key : A → Word q), width A ≤ u → q ≤ u → Computes key b b →
      Computes (cmp key) (2*b+c*(u+1)) (2*b+c*(u+1)) := by
  obtain ⟨m,hm⟩ := mux_cost
  obtain ⟨k,hk⟩ := Arithmetic.comparison_cost
  refine ⟨k+2*m+60,fun A _ _ _ q u b key ha hq h => ?_⟩
  have hc := (((h.tensor h).input (Wiring.comm A A)).seq (hk q)).seq (Pick.fst Bool Bool).compute
  have hs := (Computes.copy (A × A)).input (Wiring.comm A A)
  have he := (hc.fork (hs.fork (Computes.copy (A × A)))).seq (hm (A × A))
  apply (he.mono ?_ ?_).change
  · intro x
    simp [verdict,mux,cmp,Prod.swap]
  · simp only [width_prod,width_bool]
    have hk' := Nat.mul_le_mul_left k (by omega : q+1 ≤ u+1)
    have hm' := Nat.mul_le_mul_left m (by omega : width A + width A + 1 ≤ 2*(u+1))
    ring_nf at hk' hm' ⊢
    omega
  · rw [max_self,width_prod]
    have hq' := (round_length q).2.trans hq
    have ha' := (round_length (width A + width A)).2
    have hk' := Nat.mul_le_mul_left k (by omega : Nat.clog 2 q + 1 ≤ u+1)
    have hm' := Nat.mul_le_mul_left m (by omega :
      Nat.clog 2 (width A + width A) + 1 ≤ 2*(u+1))
    ring_nf at hk' hm' ⊢
    omega

theorem layer_cost (key : A → Word q) (n : ℕ) (h : Computes (cmp key) b b) :
    Computes (compareLayer (n:=n) key) ((n+n)*b) b := by
  have he := (cut_layout A n).trans (split_layout (Fin n) A A).symm
  have hs := ((h.rows (Fin n)).input he).output he.symm
  apply (hs.mono (by rw [Fintype.card_fin]; gcongr; omega) le_rfl).change
  intro x
  change splice (fun i => (cmp key (x (L i),x (R i))).1)
    (fun i => (cmp key (x (L i),x (R i))).2) = _
  funext j
  rcases sides j with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    by_cases h : (key (x (R i))).val < (key (x (L i))).val <;>
    simp [compareLayer,crosses,countKey,cmp,h]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem layer_marks {key : Cell A → Word q} (hk : LastBlank key)
    (x : Table A (n+n)) (i : Fin n) :
    (compareLayer key x (L i)).1 = ((x (L i)).1 || (x (R i)).1) ∧
    (compareLayer key x (R i)).1 = ((x (L i)).1 && (x (R i)).1) := by
  let a := x (L i)
  let b := x (R i)
  by_cases hab : (key b).val < (key a).val
  · have hba := hab.not_gt
    change (key (x (R i))).val < (key (x (L i))).val at hab
    simp only [compareLayer,splice_L,splice_R,crosses,countKey,hab,decide_true,if_true]
    cases ha : (x (L i)).1 <;> cases hb : (x (R i)).1 <;> simp
    exact hba (hk _ _ ha hb)
  · change ¬ (key (x (R i))).val < (key (x (L i))).val at hab
    simp only [compareLayer,splice_L,splice_R,crosses,countKey,hab,decide_false,
      Bool.false_eq_true,if_false]
    cases ha : (x (L i)).1 <;> cases hb : (x (R i)).1 <;> simp
    exact hab (hk _ _ hb ha)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem layer_same {key : Cell A → Word q} (hk : LastBlank key)
    (x y : Table A (n+n)) (h : Same x y) :
    Same (compareLayer key x) (compareLayer key y) := by
  intro j
  rcases sides j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [(layer_marks hk x i).1,(layer_marks hk y i).1,h,h]
  · rw [(layer_marks hk x i).2,(layer_marks hk y i).2,h,h]

end HexagonV2.Lookup
