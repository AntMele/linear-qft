import UnitaryQFT.Decoder.SortRoute

/-! Each column has a header holding its payload. We place the header
before its requests by appending one bit to the sort key. A single
forward scan then supplies the payload to every request. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding
variable {q n : ℕ} {A : Type} [Reg A]

abbrev Record (q : ℕ) (A : Type) := Word q × Bool × A

def tag (z : Record q A) : Word (q+1) :=
  joinEquiv q 1 (z.1,if z.2.1 then (1 : Word 1) else 0)

omit [Reg A] in
theorem tag_val (z : Record q A) : (tag z).val = z.1.val * 2 + (if z.2.1 then 1 else 0) := by
  cases h : z.2.1 <;> simp [tag,h,show (1 : Word 1).val = 1 by rfl]

theorem tag_proj : Projection (tag (q:=q) (A:=A)) := by
  have hb : Projection (fun z : Record q A => if z.2.1 then (1 : Word 1) else 0) := by
    intro i
    change Fin 1 at i
    refine .inr ⟨.inr (.inl ()),fun z => ?_⟩
    rw [Subsingleton.elim i (0 : Fin 1)]
    change bit (if z.2.1 then (1 : Word 1) else 0) 0 = z.2.1
    cases z.2.1 <;> rfl
  have hj : Projection (joinEquiv q 1) := fun j => .inr (Wiring.join q 1 j)
  exact hj.comp (projPair Projection.fst hb)

def Valid (x : Fin n → Record q A) (f : Word q → A) : Prop :=
  (∀ a, ∃ i, (x i).1 = a ∧ (x i).2.1 = false) ∧
  ∀ i, (x i).2.1 = false → (x i).2.2 = f (x i).1

omit [Reg A] in
theorem before {x : Fin n → Record q A} {f : Word q → A}
    (hs : Monotone (keys tag x)) (hv : Valid x f)
    (i : Fin n) (hi : (x i).2.1 = true) :
    ∃ j : Fin n, j.val+1 = i.val ∧ (x j).1 = (x i).1 := by
  obtain ⟨k,hk,hb⟩ := hv.1 (x i).1
  have hki : k < i := by
    by_contra! h
    have hh := hs h
    simp [keys,tag_val,hk,hb,hi] at hh
  let j : Fin n := ⟨i.val-1,by omega⟩
  have hej : j.val+1 = i.val := by simp only [j];omega
  have ha := hs (show k ≤ j by omega)
  have hc := hs (show j ≤ i by omega)
  refine ⟨j,hej,ZMod.val_injective _ ?_⟩
  simp only [keys,tag_val,hk,hb,hi] at ha hc
  split_ifs at ha hc <;> omega

theorem headers_aux (A : Type) [Reg A] (q n : ℕ) (s : ℕ) (hs : s ≤ n) :
    ∃ F : (Fin n → Record q A) → Fin n → A,
      Computes F (s * (width A*180)) ∧ ∀ x f,
        Monotone (keys tag x) → Valid x f → ∀ i : Fin n, i.val < s → F x i = f (x i).1 := by
  induction s with
  | zero =>
    exact ⟨_,(Computes.proj (Projection.const (zeros (Fin n → A)))).mono (Nat.zero_le _),
      fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ s ih =>
    obtain ⟨F,hF,h⟩ := ih (by omega)
    let i : Fin n := ⟨s,hs⟩
    let j : Fin n := ⟨s-1,by omega⟩
    let T := (Fin n → A) × Record q A
    have hb : Projection (fun z : T => z.2.2.1) :=
      Projection.fst.comp (Projection.snd.comp Projection.snd)
    have hv : Projection (fun z : T => z.1 j) := (get_proj _).comp Projection.fst
    have hw : Projection (fun z : T => z.2.2.2) :=
      Projection.snd.comp (Projection.snd.comp Projection.snd)
    let patch (z : (Fin n → A) × A) (k : Fin n) := if k = i then z.2 else z.1 k
    have hp : Projection patch := by
      rintro ⟨k,l⟩
      by_cases he : k = i
      · exact .inr ⟨.inr l,fun _ => by simp [patch,he]⟩
      · exact .inr ⟨.inl (k,l),fun _ => by simp [patch,he]⟩
    have hc := (hF.pair (Computes.proj (get_proj i (A:=Record q A)))).seq
      (((Computes.proj Projection.fst).pair (choose_cost hb hv hw)).map hp)
    refine ⟨_,hc.mono (by rw [Nat.succ_mul];omega),?_⟩
    intro x f ho hv k hk
    by_cases he : k = i
    · subst k
      simp only [patch,if_true]
      cases ha : (x i).2.1 with
      | false => exact hv.2 i ha
      | true =>
        obtain ⟨l,hl,heq⟩ := before ho hv i ha
        have hh : j = l := Fin.ext (by simp only [j,i] at *;omega)
        subst l
        exact (h x f ho hv j (by change j.val+1 = s at hl; omega)).trans (congrArg f heq)
    · simp only [patch,if_neg he]
      exact h x f ho hv k (by have hi : i.val = s := rfl;omega)

theorem headers (A : Type) [Reg A] (q n : ℕ) :
    ∃ F : (Fin n → Record q A) → Fin n → A, Computes F (n*(width A*180)) ∧
      ∀ x f, Monotone (keys tag x) → Valid x f → ∀ i, F x i = f (x i).1 := by
  obtain ⟨F,hF,h⟩ := headers_aux A q n n le_rfl
  exact ⟨F,hF,fun x f hs hv i => h x f hs hv i i.isLt⟩

end UnitaryQFT.Voting.Sort
