import UnitaryQFT.Product.MaskLinear
import UnitaryQFT.Encoding.ReadoutScatter

/-! A bounded-state version of the readout scan. Here we retain a separate
copy of the carry register for each plane until the reverse pass, so a bound
on the width of the state is needed as well as a bound on the gate count. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding Matrix Batch
variable {q a b c : ℕ} {I J K : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def Scans (f : (I → Word q) → J → Word q) (b : ℕ) :=
  ∃ (S : Type) (_ : Reg S) (start : S) (state : (I → Word q) → ℕ → S)
    (step : S × (I → Bool) → S × (J → Bool)),
    width S ≤ b ∧ Computes step b ∧ (∀ x, state x 0 = start) ∧
    ∀ x (j : Fin q), step (state x j.val,col x j) = (state x (j.val+1),col (f x) j)

namespace Scans

variable {f : (I → Word q) → J → Word q} {g : (J → Word q) → K → Word q}

theorem mono (hf : Scans f a) (h : a ≤ b) : Scans f b := by
  obtain ⟨S,hs,s,u,d,hw,hc,hi,he⟩ := hf
  exact ⟨S,hs,s,u,d,hw.trans h,hc.mono h,hi,he⟩

theorem proj {p : (I → Bool) → J → Bool} (hp : Projection p)
    (he : ∀ x j, p (col x j) = col (f x) j) : Scans f 0 :=
  ⟨Unit,inferInstance,(),fun _ _ => (),fun z => (z.1,p z.2),
    by simp, .proj (projPair Projection.fst (hp.comp Projection.snd)),fun _ => rfl,
    fun x j => Prod.ext rfl (he x j)⟩

theorem seq (hf : Scans f a) (hg : Scans g b) :
    Scans (fun x => g (f x)) (a+b) := by
  obtain ⟨S,hs,s,u,d,hw,hc,hi,he⟩ := hf
  obtain ⟨T,ht,t,v,e,hw',hc',hi',he'⟩ := hg
  let first := fun z : (S × T) × (I → Bool) => (d (z.1.1,z.2),z.1.2)
  let last := fun z : (S × (J → Bool)) × T => (z.1.1,e (z.2,z.1.2))
  have h₁ : Computes first a :=
    (hc.pre (projPair (Projection.fst.comp Projection.fst) Projection.snd)).pair
      (.proj (Projection.snd.comp Projection.fst))
  have h₂ : Computes last b := by
    simpa only [zero_add] using
      (Computes.proj (Projection.fst.comp Projection.fst)).pair
        (hc'.pre (projPair Projection.snd (Projection.snd.comp Projection.fst)))
  refine ⟨S × T,inferInstance,(s,t),fun x n => (u x n,v (f x) n),_,by rw [width_prod]; omega,
    (h₁.seq h₂).map (projPair (projPair Projection.fst (Projection.fst.comp Projection.snd))
      (Projection.snd.comp Projection.snd)),?_,?_⟩
  · intro x; simp [hi,hi']
  · intro x j; simp [first,last,he,he']

theorem pair {r : (I → Word q) → K → Word q} (hf : Scans f a) (hr : Scans r b) :
    Scans (fun x => Sum.elim (f x) (r x)) (a+b) := by
  obtain ⟨S,hs,s,u,d,hw,hc,hi,he⟩ := hf
  obtain ⟨T,ht,t,v,e,hw',hc',hi',he'⟩ := hr
  have h₁ : Computes (fun z : (S × T) × (I → Bool) => d (z.1.1,z.2)) a :=
    hc.pre (projPair (Projection.fst.comp Projection.fst) Projection.snd)
  have h₂ : Computes (fun z : (S × T) × (I → Bool) => e (z.1.2,z.2)) b :=
    hc'.pre (projPair (Projection.snd.comp Projection.fst) Projection.snd)
  let out := fun z : (S × (J → Bool)) × T × (K → Bool) =>
    ((z.1.1,z.2.1),Sum.elim z.1.2 z.2.2)
  have hw : Projection out := by
    rintro ((i|i)|⟨j|j,m⟩)
    · exact .inr ⟨.inl (.inl i),fun _ => rfl⟩
    · exact .inr ⟨.inr (.inl i),fun _ => rfl⟩
    · exact .inr ⟨.inl (.inr (j,m)),fun _ => rfl⟩
    · exact .inr ⟨.inr (.inr (j,m)),fun _ => rfl⟩
  refine ⟨S × T,inferInstance,(s,t),fun x n => (u x n,v x n),_,by rw [width_prod]; omega,
    (h₁.pair h₂).map hw,?_,?_⟩
  · intro x; simp [hi,hi']
  · intro x j
    simp only [out,he,he']
    exact Prod.ext rfl (funext fun i => by cases i <;> rfl)



/-- Add one source word to one target, leaving all other targets alone. -/
theorem edge (i : I) (j : J) :
    Scans (fun (x : I ⊕ J → Word q) (l : J) =>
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
    by simp, (hc.pair (.proj (Projection.self X))).map ho,fun x => incoming_zero _ _,?_⟩
  intro x r
  refine Prod.ext (incoming_step _ _ r).symm ?_
  funext l
  by_cases h : l = j
  · subst l; simp [out,u,v,col,addition_bit,carry,incoming]
  · simp [out,h,col]

theorem scatter {E : Type} (S : Finset E) (target : E → J) (src : E → I)
    {f : (I → Word q) → J → Word q} (hf : Scans f a) :
    Scans (fun x j => f x j + ∑ e ∈ S, if j = target e then x (src e) else 0)
      (a+76*S.card) := by
  classical
  have id' : Scans (fun x : I → Word q => x) 0 :=
    proj (Projection.self _) (fun _ _ => rfl)
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert e S he ih =>
    have h := (id'.pair ih).seq (edge (src e) (target e))
    simpa only [sum_insert he,card_insert_of_notMem he,Nat.mul_succ,zero_add,
      add_assoc,add_comm,add_left_comm,Sum.elim_inr,Sum.elim_inl] using h

theorem layer (A : Matrix J I ℤ) (ha : ∀ j i, A j i = 0 ∨ A j i = 1) (q : ℕ) :
    Scans (applyWords (s := q) A) (76*wires A) := by
  let edges := univ.filter (fun z : I × J => A z.2 z.1 = 1)
  have he : edges.card = wires A := by
    calc
      _ = ∑ _ ∈ edges, (1 : ℕ) := by simp
      _ = wires A := by
        unfold edges wires
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rcases ha j i with h|h <;> simp [h]
  have h₀ : Scans (fun (_ : I → Word q) (_ : J) => 0) 0 :=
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
    Scans (fun x : I ⊕ I → Word q => fun i => x (.inl i) + x (.inr i))
      (76*Fintype.card I) := by
  have h : Scans (fun x : I ⊕ I → Word q => x ∘ Sum.inl) 0 :=
    proj (p := fun b => b ∘ Sum.inl) (fun p => .inr ⟨(.inl p.1,p.2),fun _ => rfl⟩)
      (fun _ _ => rfl)
  simpa using scatter univ id Sum.inr h

end Scans

theorem scan_network {A : Matrix J I ℤ} (h : Network A c) (q : ℕ) :
    Scans (applyWords (s:=q) A) (76*c) := by
  rename_i _ di _ dj
  revert di dj
  induction h with
  | layer ha => intro _ _; exact Scans.layer _ ha q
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
    have pa : Scans (fun x : J ⊕ K → Word q => x ∘ Sum.inl) 0 :=
      Scans.proj (p := fun b => b ∘ Sum.inl)
        (fun p => .inr ⟨(.inl p.1,p.2),fun _ => rfl⟩) (fun _ _ => rfl)
    have pb : Scans (fun x : J ⊕ K → Word q => x ∘ Sum.inr) 0 :=
      Scans.proj (p := fun b => b ∘ Sum.inr)
        (fun p => .inr ⟨(.inr p.1,p.2),fun _ => rfl⟩) (fun _ _ => rfl)
    rw [show applyWords (s := q) (stack Aᵀ Bᵀ)ᵀ =
        fun x => applyWords A (x ∘ Sum.inl) + applyWords B (x ∘ Sum.inr)
        from funext (apply_merge A B),Nat.mul_add,Nat.mul_add]
    have h := ((pa.seq (@ha _ _)).pair (pb.seq (@hb _ _))).seq (Scans.add I q)
    rw [zero_add,zero_add] at h
    exact h
  | mono _ h ih => intro _ _; exact (@ih _ _).mono (Nat.mul_le_mul_left _ h)

end UnitaryQFT.Readout

namespace UnitaryQFT.Product.Accept
open LinearQFT LinearQFT.Circuit Finset Seed Mask Readout Matrix
open Encoding hiding Bits
variable {k C m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

/-- Setting the current mask bits to zero gives precisely the sign offset. -/
structure Reader (F : Seed.Family k C R) (m : ℕ) (S : Type) [Reg S] where
  start : S
  state : Grid (2^m) (Fin k) → Planes R m → ℕ → S
  step : S × (Fin k ⊕ R → Bool) → S × Bits k
  size : width S ≤ 76*(k+C*k+k)
  cost : Computes step (76*(k+C*k+k))
  initial : ∀ x r, state x r 0 = start
  next : ∀ x r (j : Fin m), (step (state x r j.val,Sum.elim (planes x j) (r j))).1 =
    state x r (j.val+1)
  zero : ∀ x r (j : Fin m), (step (state x r j.val,Sum.elim (planes x j) (fun _ => false))).2 =
    Mask.carry F x r j

theorem reader (F : Seed.Family k C R) (m : ℕ) :
    ∃ (S : Type) (_ : Reg S), Nonempty (Reader F m S) := by
  let A := (Batch.stack (1 : Matrix (Fin k) (Fin k) ℤ)ᵀ F.check)ᵀ
  have ha : Batch.Network A (k+C*k+k) := by
    simpa [A] using (Batch.both_one (I:=Fin k)).1.merge F.cost.2
  obtain ⟨S,hs,start,st,d,hw,hc,hi,he⟩ := scan_network ha m
  let st' := fun x : Grid (2^m) (Fin k) => fun r : Planes R m => st (Sum.elim x (decodePlanes r))
  have hs' (x : Grid (2^m) (Fin k)) (r : Planes R m) (j : Fin m) :
      d (st' x r j.val, Sum.elim (planes x j) (r j)) =
        (st' x r (j.val+1),planes (x + translate F r) j) := by
    have hu : col (Sum.elim x (decodePlanes r)) j = Sum.elim (planes x j) (r j) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrFun (congrFun (planes_decode r) j) i
    have hf : applyWords A (Sum.elim x (decodePlanes r)) = x + translate F r := by
      unfold A
      rw [← transpose_transpose F.check, apply_merge]
      funext i
      simp [applyWords,translate,Matrix.one_apply]
    simpa only [hu,hf] using he (Sum.elim x (decodePlanes r)) j
  refine ⟨S,hs,⟨⟨start,st',d,hw,hc,fun x r => hi _,fun x r j =>
    congrArg Prod.fst (hs' x r j),?_⟩⟩⟩
  intro x r j
  let t := Function.update r j (fun _ => false)
  have hlo (l : Fin m) (hl : l < j) : r l = t l := by simp [t,ne_of_lt hl]
  have hst (n : ℕ) (hn : n ≤ j.val) : st' x r n = st' x t n := by
    induction n with
    | zero => simp [st',hi]
    | succ n ih =>
      let l : Fin m := ⟨n,by omega⟩
      have hh := hs' x r l
      rw [show st' x r l.val = st' x t l.val from ih (by omega),hlo l hn,hs' x t l] at hh
      exact congrArg Prod.fst hh.symm
  have ht := hs' x t j
  rw [show t j = fun _ => false by simp [t]] at ht
  rw [hst _ le_rfl,ht,Mask.carry_low F x j r t hlo]
  funext i
  have hh := Mask.bit_translate F x t j i
  rw [show t j = fun _ => false by simp [t]] at hh
  simpa [Seed.oddBit] using hh

end UnitaryQFT.Product.Accept
