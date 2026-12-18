import LinearQFT.Bounds.Preserved
import LinearQFT.Assembly.Footprint

/-!
The lower bound for exactly the instruction semantics used by the
upper bound. Only quantum operations are charged. Every history may
have different operations and may leave a different qubit untouched.
-/

namespace LinearQFT.Physical
open Assembly Circuit Matrix Locality

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {x : Frame A} {y : Frame B} {S T : Set Wire} {U : Sq A} {t : Tape}

theorem emit (h : Emit S x U t) : Preserved x x U t := by
  induction h with
  | skip =>
    intro _ _ b a ha _ hv
    have he : b = a := by by_contra ht; exact ha (by simp [ht])
    exact he.symm ▸ hv
  | H | X | phase => exact Preserved.all (fun _ => List.mem_cons_self)
  | cnot =>
    apply Preserved.all
    rintro (i|i)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  | seq _ _ h k => exact h.seq k
  | left _ _ h => exact h.left _
  | view _ hv h => exact h.view hv hv
  | clean _ hl _ hr h => exact Preserved.clean hl h hr

theorem execution {F : Process A B} {v : F.Outcome → Tape} (h : Exec S T x y F v) :
    ∀ o, Preserved x y (F.K o) (v o) := by
  induction h with
  | coherent h => exact fun _ => emit h
  | reset => exact fun _ => Preserved.reset _
  | read h => exact fun i => Preserved.read h i
  | bind _ _ h k => exact fun o => (h o.1).seq (k o.1 o.2)
  | coins _ _ ih =>
    rintro ⟨i,j⟩ w hw b a hn r hr
    rw [touches_append,List.mem_append,not_or] at hw
    apply ih i j w hw.2 b a _ r hr
    intro he
    exact hn (by simp [Process.mix,smul_apply,he])
  | left _ _ h => exact fun o => (h o).left _
  | view _ ho hi h => exact fun o => (h o).view ho hi
  | rename _ e hk h =>
    intro o
    rw [hk]
    exact h _

variable {n q : ℕ} {ε : ℝ} {F : Process (Word n) (Word n)} {v : F.Outcome → Tape}

theorem untouched_position (ht : 2*count t < n) :
    ∃ i : Fin n, word data n i ∉ touches t := by
  by_contra! h
  have he : Finset.univ.image (word data n) ⊆ (touches t).toFinset :=
    by
      intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact List.mem_toFinset.mpr (h i)
  have hc := (Finset.card_le_card he).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (word_injective _ _),Finset.card_univ] at hc
  change Fintype.card (Fin n) ≤ _ at hc
  rw [Fintype.card_fin] at hc
  exact (not_le_of_gt ht) (hc.trans (touches_length _))

theorem input_zero {K : Sq (Word n)} (h : Preserved (word data n) (word data n) K t)
    {i : Fin n} (hi : word data n i ∉ touches t) (a : Word n) (ha : bit a i = true) :
    (K *ᵥ basis 0) a = 0 := by
  rw [mul_basis]
  by_contra he
  have hz : Here (word data n) 0 (word data n i) false := ⟨i,rfl,bit_zero _⟩
  obtain ⟨j,hj,hb⟩ := h _ hi _ _ he _ hz
  have hj' := word_injective _ _ hj
  subst j
  change bit a i = false at hb
  simp [ha] at hb

theorem lower (h : Exec S T (word data n) (word data n) F v)
    (hc : ∀ i, count (v i) ≤ q) (herr : F.DiamondLE (fourierChannel n) ε) (he : ε < 1) :
    n ≤ 2*q := by
  by_contra! hn
  have hx : TraceLE (pureState (basis (0 : Word n))) 1 := by
    simpa using TraceLE.pure (basis (0 : Word n))
  have hd := herr.noRef hx
  rw [fourierChannel,Process.single_act,pure_evolve,qft_zero] at hd
  refine (not_le_of_gt he) (error_of_low_overlap F (len_plus n) (basis 0) ?_ hd)
  intro j
  obtain ⟨i,hi⟩ := untouched_position (n := n) (t := v j) (by have := hc j; omega)
  exact overlap_half i (input_zero (execution h j) hi)

end LinearQFT.Physical
