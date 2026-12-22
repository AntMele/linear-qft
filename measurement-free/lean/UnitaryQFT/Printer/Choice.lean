import UnitaryQFT.Printer.Key

/-! A tagged position selects one of two wire maps. We read the tag once and use the underlying position only on the branch where it is defined. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}

variable {P : S → Prop} [DecidablePred P]
variable {z₁ : ∀ i, A i ⊕ B i}

theorem Fast.split (t : Test S P)
    (a : Fast (S.yes P) (fun i => u i.val))
    (b : Fast (S.no P) (fun i => u i.val)) : Fast S u :=
  ⟨Builds.split t a.quick b.quick,Budget.split (P:=P) a.bound b.bound⟩

theorem Fast.branch (t : Test S P)
    (a : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) → Fast T (fun i => u (r i)))
    (b : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) → Fast T (fun i => u (r i))) :
    Fast S u :=
  Fast.split t (a (Along.restrict S _) (fun i => i.property))
    (b (Along.restrict S _) (fun i => i.property))

theorem Fast.byValue {v : ∀ i, Fin (n i)}
    (a : FastNat S (fun i => (v i).val)) : Fast S v := ⟨a.quick,a.bits⟩

theorem Fast.side (a : Fast S z₁) : Test S (fun i => (z₁ i).isRight = true) := by
  let k (i : S) := (decide ((z₁ i).isRight = true)).toNat
  have he (i : S) : (code (z₁ i)).left = .num (k i) := by
    unfold k
    cases z₁ i <;> rfl
  refine ⟨?_,(Tiny.const S 1).narrow.le (fun _ => Bool.toNat_le _)⟩
  exact (funext he : _ = fun i => Cell.num (k i)) ▸ a.quick.left

theorem Fast.pickL (a : Fast S z₁) (h : ∀ i, z₁ i = .inl (u i)) : Fast S u := by
  have he : z₁ = fun i => .inl (u i) := funext h
  subst z₁
  exact ⟨a.quick.right,a.bound.le fun _ => le_max_right ..⟩

theorem Fast.pickR (a : Fast S z₁) (h : ∀ i, z₁ i = .inr (v₁ i)) : Fast S v₁ := by
  have he : z₁ = fun i => .inr (v₁ i) := funext h
  subst z₁
  exact ⟨a.quick.right,a.bound.le fun _ => le_max_right ..⟩

theorem Fast.either {c : ∀ i, D i} (a : Fast S z₁)
    (l : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, A (r i)}, Fast T x →
      (∀ i, z₁ (r i) = .inl (x i)) → Fast T (fun i => c (r i)))
    (b : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {y : ∀ i, B (r i)}, Fast T y →
      (∀ i, z₁ (r i) = .inr (y i)) → Fast T (fun i => c (r i))) : Fast S c := by
  apply Fast.branch a.side
  · intro T r h e
    choose y hy using fun i => Sum.isRight_iff.mp (e i)
    exact b h ((a.pull h).pickR hy) hy
  · intro T r h e
    have hc (i : T) : (z₁ (r i)).isLeft = true := by
      exact by simpa using e i
    choose x hx using fun i => Sum.isLeft_iff.mp (hc i)
    exact l h ((a.pull h).pickL hx) hx

end UnitaryQFT.Preprocessing.Wired.Printer
