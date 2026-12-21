import UnitaryQFT.Encoding.ReadoutLift

/-! A streaming implementation of an addition network. At the start
of each bit plane the state holds just the carries needed for that
plane. The cost bound is per plane and includes clearing scratch. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding
variable {q a b c : ℕ} {I J K : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def incoming (x y : Word q) (n : ℕ) :=
  decide (2^n ≤ x.val % 2^n + y.val % 2^n)

@[simp] theorem incoming_zero (x y : Word q) : incoming x y 0 = false := by simp [incoming,Nat.mod_one]

theorem incoming_step (x y : Word q) (j : Fin q) :
    incoming x y (j.val+1) = carryBit (bit x j) (bit y j) (incoming x y j.val) := by
  have hx := Nat.mod_lt x.val (by positivity : 0 < 2^j.val)
  have hy := Nat.mod_lt y.val (by positivity : 0 < 2^j.val)
  unfold incoming
  rw [mod_digit,mod_digit,digit_if,digit_if,pow_succ]
  unfold bit
  cases h : x.val.testBit j.val <;> cases h' : y.val.testBit j.val <;>
    by_cases hc : 2^j.val ≤ x.val % 2^j.val + y.val % 2^j.val <;>
    simp [hc,carryBit] <;> omega

theorem carry_cost {X : Type} [Reg X] {u v w : X → Bool}
    (hu : Projection u) (hv : Projection v) (hw : Projection w) :
    Computes (fun x => carryBit (u x) (v x) (w x)) 66 :=
  Sparse.bit_xor (.proj hu)
    ((Sparse.bit_xor (.proj hv) (.proj hu)).conjunction (Sparse.bit_xor (.proj hw) (.proj hu)))

def col (x : I → Word q) (j : Fin q) : I → Bool := fun i => bit (x i) j

def Streams (f : (I → Word q) → J → Word q) (b : ℕ) :=
  ∃ (S : Type) (_ : Reg S) (start : S) (state : (I → Word q) → ℕ → S)
    (step : S × (I → Bool) → S × (J → Bool)),
    Computes step b ∧ (∀ x, state x 0 = start) ∧
    ∀ x (j : Fin q), step (state x j.val,col x j) = (state x (j.val+1),col (f x) j)

namespace Streams

variable {f : (I → Word q) → J → Word q} {g : (J → Word q) → K → Word q}

theorem mono (hf : Streams f a) (h : a ≤ b) : Streams f b := by
  obtain ⟨S,hs,s,u,d,hc,hi,he⟩ := hf
  exact ⟨S,hs,s,u,d,hc.mono h,hi,he⟩

theorem proj {p : (I → Bool) → J → Bool} (hp : Projection p)
    (he : ∀ x j, p (col x j) = col (f x) j) : Streams f 0 :=
  ⟨Unit,inferInstance,(),fun _ _ => (),fun z => (z.1,p z.2),
    .proj (projPair Projection.fst (hp.comp Projection.snd)),fun _ => rfl,
    fun x j => Prod.ext rfl (he x j)⟩

theorem seq (hf : Streams f a) (hg : Streams g b) :
    Streams (fun x => g (f x)) (a+b) := by
  obtain ⟨S,hs,s,u,d,hc,hi,he⟩ := hf
  obtain ⟨T,ht,t,v,e,hc',hi',he'⟩ := hg
  let first := fun z : (S × T) × (I → Bool) => (d (z.1.1,z.2),z.1.2)
  let last := fun z : (S × (J → Bool)) × T => (z.1.1,e (z.2,z.1.2))
  have h₁ : Computes first a :=
    (hc.pre (projPair (Projection.fst.comp Projection.fst) Projection.snd)).pair
      (.proj (Projection.snd.comp Projection.fst))
  have h₂ : Computes last b := by
    simpa only [zero_add] using
      (Computes.proj (Projection.fst.comp Projection.fst)).pair
        (hc'.pre (projPair Projection.snd (Projection.snd.comp Projection.fst)))
  refine ⟨S × T,inferInstance,(s,t),fun x n => (u x n,v (f x) n),_,
    (h₁.seq h₂).map (projPair (projPair Projection.fst (Projection.fst.comp Projection.snd))
      (Projection.snd.comp Projection.snd)),?_,?_⟩
  · intro x; simp [hi,hi']
  · intro x j; simp [first,last,he,he']

theorem pair {r : (I → Word q) → K → Word q} (hf : Streams f a) (hr : Streams r b) :
    Streams (fun x => Sum.elim (f x) (r x)) (a+b) := by
  obtain ⟨S,hs,s,u,d,hc,hi,he⟩ := hf
  obtain ⟨T,ht,t,v,e,hc',hi',he'⟩ := hr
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
  refine ⟨S × T,inferInstance,(s,t),fun x n => (u x n,v x n),_,
    (h₁.pair h₂).map hw,?_,?_⟩
  · intro x; simp [hi,hi']
  · intro x j
    simp only [out,he,he']
    exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

end Streams

end UnitaryQFT.Readout
