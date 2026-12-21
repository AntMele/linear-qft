import UnitaryQFT.Encoding.ReadoutStream

/-! Running an arbitrary integer addition network one bit plane at a
time costs at most 76 Boolean circuit operations per addition. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding Matrix Batch
variable {q a b c : ℕ} {I J K : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

namespace Streams

/-- Add one source word to one target, leaving all other targets alone. -/
theorem edge (i : I) (j : J) :
    Streams (fun (x : I ⊕ J → Word q) (l : J) =>
      x (.inr l) + if l = j then x (.inl i) else 0) 76 := by
  let X := Bool × (I ⊕ J → Bool)
  let u := fun x : X => x.2 (.inr j)
  let v := fun x : X => x.2 (.inl i)
  have hu : Projection u := fun p => .inr ⟨Sum.inr (.inr j,p),fun _ => rfl⟩
  have hv : Projection v := fun p => .inr ⟨Sum.inr (.inl i,p),fun _ => rfl⟩
  have hc := (carry_cost hu hv Projection.fst).pair
    (Sparse.bit_xor (Sparse.bit_xor (.proj hu) (.proj hv)) (.proj Projection.fst))
  let out := fun z : (Bool × Bool) × X =>
    (z.1.1,fun l : J => if l = j then z.1.2 else z.2.2 (.inr l))
  have ho : Projection out := by
    rintro (p|⟨l,p⟩)
    · exact .inr ⟨Sum.inl (.inl p),fun _ => rfl⟩
    · by_cases h : l = j
      · exact .inr ⟨Sum.inl (.inr p),fun _ => by simp [out,h]⟩
      · exact .inr ⟨Sum.inr (.inr (.inr l,p)),fun _ => by simp [out,h]; rfl⟩
  refine ⟨Bool,inferInstance,false,fun x => incoming (x (.inr j)) (x (.inl i)),_,
    (hc.pair (.proj (Projection.self X))).map ho,fun x => incoming_zero _ _,?_⟩
  intro x r
  refine Prod.ext (incoming_step _ _ r).symm ?_
  funext l
  by_cases h : l = j
  · subst l; simp [out,u,v,col,addition_bit,carry,incoming]
  · simp [out,h,col]

theorem scatter {E : Type} (S : Finset E) (target : E → J) (src : E → I)
    {f : (I → Word q) → J → Word q} (hf : Streams f a) :
    Streams (fun x j => f x j + ∑ e ∈ S, if j = target e then x (src e) else 0)
      (a+76*S.card) := by
  classical
  have id' : Streams (fun x : I → Word q => x) 0 :=
    proj (Projection.self _) (fun _ _ => rfl)
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert e S he ih =>
    have h := (id'.pair ih).seq (edge (src e) (target e))
    simpa only [sum_insert he,card_insert_of_notMem he,Nat.mul_succ,zero_add,
      add_assoc,add_comm,add_left_comm,Sum.elim_inr,Sum.elim_inl] using h

theorem layer (A : Matrix J I ℤ) (ha : ∀ j i, A j i = 0 ∨ A j i = 1) (q : ℕ) :
    Streams (applyWords (s := q) A) (76*wires A) := by
  let edges := univ.filter (fun z : I × J => A z.2 z.1 = 1)
  have he : edges.card = wires A := by
    calc
      _ = ∑ _ ∈ edges, (1 : ℕ) := by simp
      _ = wires A := by
        unfold edges wires
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rcases ha j i with h|h <;> simp [h]
  have h₀ : Streams (fun (_ : I → Word q) (_ : J) => 0) 0 :=
    proj (Projection.const (fun _ => false)) (fun _ _ => by funext j; exact (bit_zero _).symm)
  have hc := scatter edges Prod.snd Prod.fst h₀
  rw [he,zero_add] at hc
  suffices applyWords (s := q) A = (fun x => fun j =>
      0 + ∑ e ∈ edges, if j = e.2 then x e.1 else 0) by rw [this]; exact hc
  funext x j
  unfold edges applyWords
  rw [zero_add,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · rcases ha j i with h|h <;> simp [h]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

theorem add (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) :
    Streams (fun x : I ⊕ I → Word q => fun i => x (.inl i) + x (.inr i))
      (76*Fintype.card I) := by
  have h : Streams (fun x : I ⊕ I → Word q => x ∘ Sum.inl) 0 :=
    proj (p := fun b => b ∘ Sum.inl) (fun p => .inr ⟨(.inl p.1,p.2),fun _ => rfl⟩)
      (fun _ _ => rfl)
  simpa using scatter univ id Sum.inr h

end Streams

theorem stream_network {A : Matrix J I ℤ} (h : Network A c) (q : ℕ) :
    Streams (applyWords (s:=q) A) (76*c) := by
  rename_i _ di _ dj
  revert di dj
  induction h with
  | layer ha => intro _ _; exact Streams.layer _ ha q
  | @seq I J K _ _ _ A B a b _ _ ha hb =>
    intro _ _
    classical
    rw [Nat.mul_add,show applyWords (s := q) (B*A) =
      fun x => applyWords B (applyWords A x) from funext (apply_mul B A)]
    exact (@ha _ _).seq (@hb _ _)
  | @pair I J K _ _ _ A B a b _ _ ha hb =>
    intro _ dec
    classical
    have heal : dec = (fun a b => instDecidableEqSum a b) := Subsingleton.elim _ _
    subst dec
    have he : applyWords (s := q) (stack A B) =
        fun x => Sum.elim (applyWords A x) (applyWords B x) := by
      funext x j
      cases j <;> rfl
    rw [he,Nat.mul_add]
    exact (@ha _ _).pair (@hb _ _)
  | @merge I J K _ _ _ A B a b _ _ ha hb =>
    intro dec _
    classical
    have heal : dec = (fun a b => instDecidableEqSum a b) := Subsingleton.elim _ _
    subst dec
    have pa : Streams (fun x : J ⊕ K → Word q => x ∘ Sum.inl) 0 :=
      Streams.proj (p := fun b => b ∘ Sum.inl)
        (fun p => .inr ⟨(.inl p.1,p.2),fun _ => rfl⟩) (fun _ _ => rfl)
    have pb : Streams (fun x : J ⊕ K → Word q => x ∘ Sum.inr) 0 :=
      Streams.proj (p := fun b => b ∘ Sum.inr)
        (fun p => .inr ⟨(.inr p.1,p.2),fun _ => rfl⟩) (fun _ _ => rfl)
    rw [show applyWords (s := q) (stack Aᵀ Bᵀ)ᵀ =
        fun x => applyWords A (x ∘ Sum.inl) + applyWords B (x ∘ Sum.inr)
        from funext (apply_merge A B),Nat.mul_add,Nat.mul_add]
    have h := ((pa.seq (@ha _ _)).pair (pb.seq (@hb _ _))).seq (Streams.add I q)
    rw [zero_add,zero_add] at h
    exact h
  | mono _ h ih => intro _ _; exact (@ih _ _).mono (Nat.mul_le_mul_left _ h)

end UnitaryQFT.Readout
