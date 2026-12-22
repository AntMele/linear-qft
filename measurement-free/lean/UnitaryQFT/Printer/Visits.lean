import UnitaryQFT.Printer.Scan

/-! An enclosing loop is charged once per entry in addition to the inner work. When an entire row has width zero, the program skips the loop. This also covers empty registers. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}
variable {l : ∀ i, List (A i)}
variable {F : ∀ i, A i → List (B i)} {P : S → Prop} [DecidablePred P]

theorem Lists.tighten (a : Lists S g l) (v : Budget S b g) (ht : ∀ i, (l i).length ≤ b i) :
    Lists S b l := ⟨a.program.compose v,ht,a.fields⟩

theorem Lists.split (t : Test S P)
    (u : Lists (S.yes P) (fun i => g i.val) (fun i => l i.val))
    (v : Lists (S.no P) (fun i => g i.val) (fun i => l i.val)) : Lists S g l := by
  obtain ⟨d,h⟩ := u.fields
  obtain ⟨e,k⟩ := v.fields
  refine ⟨Builds.split t u.program v.program,fun i => ?_,max d e, fun i x hx => ?_⟩
  · by_cases hi : P i
    · exact u.bound ⟨i,hi⟩
    · exact v.bound ⟨i,hi⟩
  · by_cases hi : P i
    · exact (h ⟨i,hi⟩ _ hx).trans (units.mono (le_max_left ..) i)
    · exact (k ⟨i,hi⟩ _ hx).trans (units.mono (le_max_right ..) i)

theorem Lists.branch (t : Test S P)
    (a : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) →
      Lists T (fun i => g (r i)) (fun i => l (r i)))
    (d : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) →
      Lists T (fun i => g (r i)) (fun i => l (r i))) : Lists S g l :=
  Lists.split t (a (Along.restrict S _) (fun i => i.property))
    (d (Along.restrict S _) (fun i => i.property))

theorem Lists.unused (h : ∀ i, l i = []) (g : S → ℕ) : Lists S g l :=
  (funext h).symm ▸ ((Lists.empty S A).mono (b:=g) fun _ => zero_le _)

theorem Lists.visit (a : Lists S g l)
    (h : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {u : ∀ i, A (r i)}, Fast T u →
      Lists T (fun i => b (r i)) (fun i => F (r i) (u i)))
    (hs : Budget S (fun i => g i*b i) g) :
    Lists S (fun i => g i*b i) (fun i => (l i).flatMap (F i)) := by
  have hb (i : S) (x) (hx : x ∈ l i) : (F i x).length ≤ b i :=
    (h (Along.entry l) a.entry).bound ⟨i,x,hx⟩
  refine (a.flatMapAt (h (Along.entry l) a.entry)).tighten ?_ fun i =>
    (times_bound (hb i)).trans (Nat.mul_le_mul_right _ (a.bound i))
  exact ((Budget.id S _).add hs).le (fun i => (by simp [mul_add]))

theorem Lists.flatMap (a : Lists S g l) (hb : FastNat S b)
    (h : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {u : ∀ i, A (r i)}, Fast T u →
      Lists T (fun i => b (r i)) (fun i => F (r i) (u i))) :
    Lists S (fun i => g i*b i) (fun i => (l i).flatMap (F i)) := by
  apply Lists.branch (P:=fun i => b i = 0) (hb.eq (.const S 0))
  · intro T r t ht
    apply Lists.unused
    intro i
    apply List.eq_nil_of_length_eq_zero
    have hh := times_bound (l:=l (r i)) (v:=F (r i)) (b:=b (r i)) (fun x hx =>
      (h (Along.entry l) a.entry).bound ⟨r i,x,hx⟩)
    rw [ht i,mul_zero] at hh
    exact Nat.eq_zero_of_le_zero hh
  · intro T r t ht
    exact (a.pull t).visit (F:=fun i => F (r i)) (b:=fun i => b (r i))
      (fun z => h (t.comp z)) (Budget.same fun i =>
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (ht i)))

theorem Lists.map {φ : ∀ i, A i → B i} (a : Lists S g l) (h : Map S φ) :
    Lists S g (fun i => (l i).map (φ i)) := by
  have u := a.visit (F:=fun i x => [φ i x]) (b:=fun _ => 1)
    (fun z _ hx => Lists.single (h.on z hx)) (Budget.same (by simp))
  simpa only [flatMap_one, mul_one] using u

end UnitaryQFT.Preprocessing.Wired.Printer
