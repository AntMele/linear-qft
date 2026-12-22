import UnitaryQFT.Printer.Branch

/-! Wire positions use only indices, pairs and tagged choices. A program returning a position must compute its whole representation. In particular, a function on positions is not available as a single reference. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

class Key (α : Type) where
  code : α → Cell
  inj : Function.Injective code

export Key (code)

instance : Key ℕ := ⟨.num,fun _ _ h => Cell.num.inj h⟩
instance : Key (Fin n) := ⟨fun x => .num x.val,fun _ _ h => Fin.ext (Cell.num.inj h)⟩
instance : Key Unit := ⟨fun _ => .num 0,fun _ _ _ => rfl⟩
instance : Key Empty := ⟨Empty.elim,fun x => x.elim⟩
instance : Key Bool := ⟨fun x => .num x.toNat,by rintro (_|_) (_|_) <;> simp⟩

instance {α β : Type} [Key α] [Key β] : Key (α × β) where
  code x := .pair (code x.1) (code x.2)
  inj _ _ h := Prod.ext (Key.inj (Cell.pair.inj h).1) (Key.inj (Cell.pair.inj h).2)

instance {α β : Type} [Key α] [Key β] : Key (α ⊕ β) where
  code := Sum.elim (fun x => .pair (.num 0) (code x)) (fun y => .pair (.num 1) (code y))
  inj := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Key.inj (Cell.pair.inj h).2)
    · cases (Cell.pair.inj h).1
    · cases (Cell.pair.inj h).1
    · exact congrArg Sum.inr (Key.inj (Cell.pair.inj h).2)

instance {α : Type} [Key α] {P : α → Prop} : Key (Subtype P) :=
  ⟨fun x => code x.val,fun _ _ h => Subtype.ext (Key.inj h)⟩

def Cell.width : Cell → ℕ
  | .num x => x.size
  | .pair x y => max x.width y.width
  | .store _ => 0

def width {α : Type} [Key α] (x : α) := (code x).width

structure Fast (S : Frame) {A : S → Type} [∀ i, Key (A i)] (u : ∀ i, A i) : Prop where
  quick : Quick S (fun i => code (u i))
  bound : Tiny S (fun i => width (u i))

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}

theorem Fast.pull (a : Fast S u) (h : Along T S r) : Fast T (fun i => u (r i)) :=
  ⟨a.quick.pull h,a.bound.pull h.toOver⟩

theorem Fast.trivial (S : Frame) : Fast S (fun _ => ()) :=
  ⟨Quick.literal S 0,Tiny.const S _⟩

theorem FastNat.fast (u : FastNat S x) : Fast S x := ⟨u.quick,u.bits⟩
theorem Fast.nat (u : Fast S x) : FastNat S x := ⟨u.quick,u.bound⟩

theorem FastNat.fin (u : FastNat S x) (t : ∀ i, x i < n i) :
    Fast S (fun i => (⟨x i,t i⟩ : Fin (n i))) := ⟨u.quick,u.bits⟩

theorem Fast.val {j : ∀ i, Fin (n i)} (u : Fast S j) :
    FastNat S (fun i => (j i).val) := ⟨u.quick,u.bound⟩

theorem Fast.bool {j : S → Bool} (u : Fast S j) :
    FastNat S (fun i => (j i).toNat) := ⟨u.quick,u.bound⟩

theorem FastNat.bool {j : S → Bool} (u : FastNat S (fun i => (j i).toNat)) : Fast S j :=
  ⟨u.quick,u.bits⟩

theorem Fast.fixed (S : Frame) (b : Bool) : Fast S (fun _ => b) :=
  FastNat.bool (.const S _)

theorem Fast.pair (a : Fast S u) (b : Fast S v₁) : Fast S (fun i => (u i,v₁ i)) := by
  refine ⟨a.quick.pair b.quick,(a.bound.add b.bound).le (fun i => ?_)⟩
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem Fast.fst {p : ∀ i, A i × B i} (a : Fast S p) : Fast S (fun i => (p i).1) :=
  ⟨a.quick.left,a.bound.le (fun _ => le_max_left ..)⟩

theorem Fast.snd {p : ∀ i, A i × B i} (a : Fast S p) : Fast S (fun i => (p i).2) :=
  ⟨a.quick.right,a.bound.le (fun _ => le_max_right ..)⟩

theorem Fast.inl (B : S → Type) [∀ i, Key (B i)] (a : Fast S u) :
    Fast S (fun i => (Sum.inl (u i) : A i ⊕ B i)) :=
  ⟨(Quick.literal S 0).pair a.quick,((Tiny.const S (Nat.size 0)).add a.bound).le
    (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))⟩

theorem Fast.inr (A : S → Type) [∀ i, Key (A i)] (a : Fast S v₁) :
    Fast S (fun i => (Sum.inr (v₁ i) : A i ⊕ B i)) :=
  ⟨(Quick.literal S 1).pair a.quick,((Tiny.const S (Nat.size 1)).add a.bound).le
    (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))⟩

end UnitaryQFT.Preprocessing.Wired.Printer
