import UnitaryQFT.Circuit.Routing
import LinearQFT.Bounds.Lower

/-! Lower bound for the actual H, T, CNOT alphabet, with arbitrary work
registers. Only the target bit of a CNOT can change. Thus n gates are
necessary in this alphabet, even though the paper only needs n/2. -/

noncomputable section
namespace UnitaryQFT
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]

/-- Every nonzero matrix element agrees on each wire outside S. -/
def Changes (U : Sq A) (S : Finset (Pos A)) : Prop :=
  ∀ y x, U y x ≠ 0 → ∀ i, i ∉ S → atBit y i = atBit x i

omit [DecidableEq A] in
theorem Changes.mul {U V : Sq A} {S T : Finset (Pos A)} (h : Changes U S) (k : Changes V T) :
    Changes (U * V) (S ∪ T) := by
  intro y x hxy i hi
  rw [Matrix.mul_apply] at hxy
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hz
  simp only [mem_union, not_or] at hi
  exact (h _ _ hu i hi.1).trans (k _ _ hv i hi.2)

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem Changes.left {U : Sq A} {S : Finset (Pos A)} (h : Changes U S) :
    Changes (onLeft U B) (S.image Sum.inl) := by
  rintro ⟨y,a⟩ ⟨x,b⟩ hy
  rw [onLeft_apply] at hy
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl] at hy
    rintro (i|i) hi
    · exact h _ _ hy i (fun hh => hi (Finset.mem_image_of_mem _ hh))
    · rfl
  · simp [hab] at hy

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Changes.view {U : Sq A} {S : Finset (Pos A)} (h : Changes U S)
    {e : B ≃ A} (he : Wiring e) :
    ∃ T : Finset (Pos B), T.card ≤ S.card ∧ Changes (U.submatrix e e) T := by
  obtain ⟨r,hr⟩ := he.positions
  refine ⟨S.image r,card_image_le,?_⟩
  intro y x hy i hi
  obtain ⟨j,rfl⟩ := r.surjective i
  rw [← hr, ← hr]
  exact h _ _ hy j fun hj => hi (mem_image_of_mem _ hj)

theorem Changes.clean {U : Sq A} {V : Sq (A × B)} {S : Finset (Pos (A × B))}
    (h : Changes V S) (he : V * zeroIn A B = zeroIn A B * U) :
    ∃ T : Finset (Pos A), T.card ≤ S.card ∧ Changes U T := by
  let T := univ.filter (fun i : Pos A => (Sum.inl i : Pos A ⊕ Pos B) ∈ S)
  have hc : T.card ≤ S.card := by
    apply card_le_card_of_injOn (Sum.inl : Pos A → Pos A ⊕ Pos B)
    · intro i hi
      exact (mem_filter.mp hi).2
    · exact Sum.inl_injective.injOn
  refine ⟨T,hc,?_⟩
  intro y x hy i hi
  have hh : V (y,zeros B) (x,zeros B) ≠ 0 := by
    change V * init A (zeros B) = init A (zeros B) * U at he
    rw [← mul_init (zeros B) V, he, init_mul, if_pos rfl]
    exact hy
  exact h _ _ hh (.inl i) (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))

theorem gate_support {U : Sq A} {g : ℕ} (h : Discrete U g) :
    ∃ S : Finset (Pos A), S.card ≤ g ∧ Changes U S := by
  induction h with
  | skip =>
    refine ⟨∅, le_rfl, ?_⟩
    intro y x hy i _
    by_cases h : y = x
    · rw [h]
    · simp [h] at hy
  | had =>
    exact ⟨univ,by rw [card_univ]; exact width_bool.le,fun _ _ _ i hi => (hi (mem_univ i)).elim⟩
  | piOverFour =>
    refine ⟨∅, by simp, ?_⟩
    intro y x hy i _
    by_cases h : y = x
    · rw [h]
    · simp [Compiler.T,rotation,h] at hy
  | cnot =>
    refine ⟨{Sum.inr ()},by simp,?_⟩
    rintro ⟨y,b⟩ ⟨x,a⟩ hy (i|i) hi
    · by_cases h : y = x
      · exact h
      · simp [perm,cx,h] at hy
    · exact (hi (by cases i; simp)).elim
  | mul _ _ ih ih' =>
    obtain ⟨S,hs,hS⟩ := ih
    obtain ⟨T,ht,hT⟩ := ih'
    exact ⟨_,(card_union_le S T).trans (Nat.add_le_add hs ht),hS.mul hT⟩
  | left _ _ ih =>
    obtain ⟨S,hs,hS⟩ := ih
    exact ⟨_,card_image_le.trans hs,hS.left⟩
  | view _ he ih =>
    obtain ⟨S,hs,hS⟩ := ih
    obtain ⟨T,ht,hT⟩ := hS.view he
    exact ⟨T, ht.trans hs,hT⟩
  | clean _ he ih =>
    obtain ⟨S,hs,hS⟩ := ih
    obtain ⟨T,ht,hT⟩ := hS.clean he
    exact ⟨T,by omega,hT⟩
  | mono _ hg ih =>
    obtain ⟨S,hs,hS⟩ := ih
    exact ⟨_,hs.trans hg,hS⟩

/-- With one input wire untouched, the output on zero has overlap
probability at most one half with the uniform superposition. -/
theorem gate_lower {n g : ℕ} {W : Sq (Word n × B)} {z : B}
    (h : Discrete W g)
    (he : Process.diamond (reduced W z) (fourierChannel n) < 1) : n ≤ g := by
  by_contra! hsmall
  obtain ⟨S,hs,hS⟩ := gate_support h
  have hc : ¬ ∀ i : Fin n, (Sum.inl i : Fin n ⊕ Pos B) ∈ S := by
    intro hall
    have hc : (univ.image (Sum.inl : Fin n → Fin n ⊕ Pos B)) ⊆ S := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hall j
    have hh := card_le_card hc
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin] at hh
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have ht : (reduced W z).TP :=
    (Process.TP.single (h.iso.mul (init_iso z))).seq readRight_tp
  have hD := (Process.diamond_le ht (fourier_tp n) _).mp le_rfl
  have hx : TraceLE (pureState (basis (0 : Word n))) 1 := by
    simpa using TraceLE.pure (basis (0 : Word n))
  have hd := hD.noRef hx
  rw [fourierChannel, Process.single_act, pure_evolve, qft_zero] at hd
  refine (not_le_of_gt he) (error_of_low_overlap _ (len_plus n) (basis 0) ?_ hd)
  rintro ⟨_,r⟩
  apply Locality.overlap_half i
  intro x hx'
  rw [mul_basis]
  change ((readRight (Word n) B).K r * (W * init (Word n) z)) x 0 = 0
  rw [readRight_mul, mul_init]
  by_contra hn
  have hh : bit x i = bit (0 : Word n) i := hS _ _ hn (.inl i) hi
  simp [hx'] at hh

end UnitaryQFT
