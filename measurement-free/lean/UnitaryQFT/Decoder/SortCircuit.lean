import UnitaryQFT.Decoder.SortMerge
import UnitaryQFT.Encoding.CompareCounts

/-! A comparator subtracts the two keys on one extra bit.
The high bit controls the exchange of both records. We keep it
to undo the exchange when returning the answers. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding

variable {I X A B : Type} [Fintype I] [DecidableEq I] [Reg X] [Reg A] [Reg B] {q : ℕ}

theorem less_cost {x y : X → Word q} (hx : Projection x) (hy : Projection y) :
    Computes (fun z => decide ((x z).val < (y z).val)) (300*(q+1)) := by
  let f (z : X) := ((x z).val : Word (q+1))
  let g (z : X) := ((y z).val : Word (q+1))
  have ha := (difference_compute (q+1)).pre (projPair ((Projection.widen q (q+1)).comp hx)
    ((Projection.widen q (q+1)).comp hy))
  have hb : Computes (fun z => f z-g z + (2^q:Word (q+1))) _ :=
    ha.seq (sum_words (Projection.self _) (Projection.const (2^q:Word (q+1))))
  have hc : Projection (fun t : Word (q+1) => bit t q) :=
    fun _ => .inr ⟨⟨q,by omega⟩,fun _ => rfl⟩
  convert (hb.map hc).negate.mono (show _ ≤ 300*(q+1) by unfold addBudget;omega) using 1
  funext z
  have he : f z-g z + (2^q:Word (q+1)) =
      f z + ((2^q-(y z).val : ℕ) : Word (q+1)) := by
    rw [Nat.cast_sub (ZMod.val_lt (y z)).le]
    unfold g
    push_cast
    ring
  rw [he,show bit (f z + _) q = _ from threshold_bit (x z) (ZMod.val_lt (y z)).le]
  by_cases h : (x z).val < (y z).val
  · rw [decide_eq_true h,decide_eq_false (not_le.mpr h)];rfl
  · rw [decide_eq_false h,decide_eq_true (not_lt.mp h)];rfl

/-- A projected control selects either of two projected registers. -/
theorem choose_cost {b : X → Bool} {v w : X → A} (hb : Projection b)
    (hv : Projection v) (hw : Projection w) :
    Computes (fun x => if b x then v x else w x) (width A * 180) := by
  have hc : Computes (fun x i => atBit (if b x then v x else w x) i) (width A * 180) := by
    apply Computes.assemble
    intro i
    have pri : Projection (fun a : A => atBit a i) := fun _ => .inr ⟨i,fun _ => rfl⟩
    have hc := Computes.proj hb
    have hl := (hc.conjunction (Computes.proj (pri.comp hv))).negate
    have hr := (hc.negate.conjunction (Computes.proj (pri.comp hw))).negate
    convert (hl.conjunction hr).negate.mono (by decide : _ ≤ 180) using 1
    funext x
    cases b x <;> simp
  have hp : Projection (Reg.enc (A:=A)).symm := by
    intro i
    exact .inr ⟨(i,()),fun z => congrFun ((Reg.enc (A:=A)).apply_symm_apply z) i⟩
  convert hc.map hp using 1
  funext x
  exact ((Reg.enc (A:=A)).symm_apply_apply _).symm

theorem get_proj (i : I) : Projection (fun x : I → A => x i) :=
  fun j => .inr ⟨(i,j),fun _ => rfl⟩

theorem switch_cost (A : Type) [Reg A] (c : I × I) :
    Computes (fun z : (I → A) × Bool => z.1 ∘ switch c z.2) (width A*360) := by
  let D := (I → A) × Bool
  have hx : Projection (fun z : D => z.1 c.1) := (get_proj _).comp Projection.fst
  have hy : Projection (fun z : D => z.1 c.2) := (get_proj _).comp Projection.fst
  let patch := fun (z : (I → A) × (A × A)) (i : I) =>
    if i = c.1 then z.2.1 else if i = c.2 then z.2.2 else z.1 i
  have hp : Projection patch := by
    rintro ⟨i,j⟩
    by_cases h : i = c.1
    · exact .inr ⟨.inr (.inl j),fun z => by simp [patch,h]⟩
    by_cases k : i = c.2
    · exact .inr ⟨.inr (.inr j),fun z => by simp only [patch,at_array,if_neg h,if_pos k];rfl⟩
    exact .inr ⟨.inl (i,j),fun z => by simp [patch,h,k]⟩
  have hs := (choose_cost Projection.snd hy hx).pair (choose_cost Projection.snd hx hy)
  convert (((Computes.proj Projection.fst).pair hs).map hp).mono
    (by omega : _ ≤ width A*360) using 1
  funext z; rcases z with ⟨x,b⟩
  funext i
  by_cases h : i = c.1
  · subst i
    cases b <;> simp [switch,patch]
  by_cases k : i = c.2
  · subst i
    cases b <;> simp [switch,patch,h]
  cases b <;> simp [switch,patch,h,k,Equiv.swap_apply_of_ne_of_ne h k]

def keys (key : A → Word q) (x : I → A) (i : I) := (key (x i)).val

def step (key : A → Word q) (c : I × I) (x : I → A) :=
  let b := flip c (keys key x)
  (x ∘ switch c b,b)

theorem step_cost {key : A → Word q} (h : Projection key) (c : I × I) :
    Computes (step key c) (300*(q+1)+width A*360) := by
  have hb := less_cost (h.comp (get_proj c.2)) (h.comp (get_proj c.1))
  have h₁ := (Computes.proj (Projection.self (I → A))).pair hb
  exact (h₁.seq ((switch_cost A c).pair (Computes.proj Projection.snd))).mono (by omega)

end UnitaryQFT.Voting.Sort
