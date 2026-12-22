import UnitaryQFT.Printer.Visits

/-! A printed gate stores its tag and its one or two wire indices. The proof of distinctness in a CNOT is not stored. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


abbrev Fields (n : ℕ) := Fin n ⊕ Fin n ⊕ {x : Fin n × Fin n // x.1 ≠ x.2}

def record : Gate n → Fields n
  | .H i => .inl i
  | .T i => .inr (.inl i)
  | .CNOT i j h => .inr (.inr ⟨(i,j),h⟩)

def restore : Fields n → Gate n
  | .inl i => .H i
  | .inr (.inl i) => .T i
  | .inr (.inr a) => .CNOT a.val.1 a.val.2 a.property

theorem restored (x : Gate n) : restore (record x) = x := by cases x <;> rfl

instance (n : ℕ) : Key (Gate n) where
  code x := code (record x)
  inj _ _ h := Function.LeftInverse.injective (@restored n) (Key.inj h)

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}
variable {l : ∀ i, List (A i)}

theorem Fast.record {j : ∀ i, Gate (n i)} (u : Fast S j) :
    Fast S (fun i => Printer.record (j i)) := ⟨u.quick,u.bound⟩

theorem Fast.made {j : ∀ i, Gate (n i)} (u : Fast S (fun i => Printer.record (j i))) :
    Fast S j := ⟨u.quick,u.bound⟩

theorem Fast.hadamard {j : ∀ i, Fin (n i)} (u : Fast S j) :
    Fast S (fun i => Gate.H (j i)) :=
  Fast.made (u.inl _)

theorem Fast.phase {j : ∀ i, Fin (n i)} (u : Fast S j) :
    Fast S (fun i => Gate.T (j i)) :=
  Fast.made ((u.inl _).inr _)

theorem Fast.cnot {j k : ∀ i, Fin (n i)} (u : Fast S j) (v : Fast S k)
    (ht : ∀ i, j i ≠ k i) : Fast S (fun i => Gate.CNOT (j i) (k i) (ht i)) := by
  let z (i : S) : {x : Fin (n i) × Fin (n i) // x.1 ≠ x.2} := ⟨(j i,k i),ht i⟩
  have hz : Fast S z := ⟨(u.pair v).quick,(u.pair v).bound⟩
  exact Fast.made ((hz.inr _).inr _)

theorem Fast.subtype {P : ∀ i, A i → Prop} {j : ∀ i, {x : A i // P i x}}
    (u : Fast S j) : Fast S (fun i => (j i).val) := ⟨u.quick,u.bound⟩

theorem Lists.either {z₁ : ∀ i, B i ⊕ D i} (a : Fast S z₁)
    (left : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, B (r i)}, Fast T x →
      (∀ i, z₁ (r i) = .inl (x i)) → Lists T (fun i => g (r i)) (fun i => l (r i)))
    (right : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, D (r i)}, Fast T x →
      (∀ i, z₁ (r i) = .inr (x i)) → Lists T (fun i => g (r i)) (fun i => l (r i))) :
    Lists S g l := by
  apply Lists.branch a.side
  · intro T r h e
    choose y hy using fun i => Sum.isRight_iff.mp (e i)
    exact right h ((a.pull h).pickR hy) hy
  · intro T r h e
    have hc (i : T) : (z₁ (r i)).isLeft = true := by simpa using e i
    choose x hx using fun i => Sum.isLeft_iff.mp (hc i)
    exact left h ((a.pull h).pickL hx) hx

theorem Lists.readGate {j : ∀ i, Gate (n i)} (a : Fast S j)
    (hH : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, Fin (n (r i))}, Fast T x →
      (∀ i, j (r i) = .H (x i)) → Lists T (fun i => g (r i)) (fun i => l (r i)))
    (hT : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, Fin (n (r i))}, Fast T x →
      (∀ i, j (r i) = .T (x i)) → Lists T (fun i => g (r i)) (fun i => l (r i)))
    (hC : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x y : ∀ i, Fin (n (r i))}, Fast T x → Fast T y →
      ∀ h : ∀ i, x i ≠ y i, (∀ i, j (r i) = .CNOT (x i) (y i) (h i)) →
      Lists T (fun i => g (r i)) (fun i => l (r i))) : Lists S g l := by
  apply Lists.either a.record
  · intro T r h x hx he
    exact hH h hx fun i => (restored _).symm.trans (congrArg restore (he i))
  · intro T r h z hz he
    apply Lists.either hz
    · intro U q k x hx hf
      exact hT (h.comp k) hx fun i => (restored _).symm.trans
        (congrArg restore ((he _).trans (congrArg Sum.inr (hf i))))
    · intro U q k x hx hf
      exact hC (h.comp k) hx.subtype.fst hx.subtype.snd (fun i => (x i).property)
        fun i => (restored _).symm.trans (congrArg restore ((he _).trans (congrArg Sum.inr (hf i))))

end UnitaryQFT.Preprocessing.Wired.Printer
