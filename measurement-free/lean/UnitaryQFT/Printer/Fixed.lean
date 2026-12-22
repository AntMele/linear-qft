import UnitaryQFT.Printer.Read

/-! A fixed circuit fragment can be part of the finite program. The constant here is independent of every index in the family. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}

theorem Quick.fixedCell (S : Frame) (v : Cell) : Quick S (fun _ => v) := by
  refine Cell.rec (motive_1:=fun y => Quick S (fun _ => y))
    (motive_2:=fun l => Quick S (fun _ => .store l)) (Quick.literal S)
    (fun _ _ h t => h.pair t) (fun _ h => h) ?_ ?_ v
  · exact ⟨.empty,fun _ => rfl,Tiny.const S 1⟩
  · rintro head tail ⟨p,hp,tp⟩ ⟨q,hq,tq⟩
    refine ⟨.append (.single p) q,fun i => ?_,((tp.inc.add tq).add (Tiny.const S 2))⟩
    change Cell.tape ([Out S p i] ++ (Out S q i).list) = _
    rw [hp,hq]
    change Cell.store (Tape.cons head (Tape.ofList tail.toList)) = _
    rw [Tape.ofList_toList]

theorem Fast.constant (S : Frame) {α : Type} [Key α] (v : α) : Fast S (fun _ => v) :=
  ⟨Quick.fixedCell S _,Tiny.const S _⟩

theorem Lists.constant (S : Frame) {α : Type} [Key α] (l : List α) :
    Lists S (fun _ => l.length) (fun _ => l) := by
  induction l with
  | nil => exact Lists.empty S _
  | cons a l ih =>
    exact ((Lists.single (Fast.constant S a)).append ih).mono (by simp [add_comm])

theorem Fast.impossible {I : S → Type} [∀ i, Key (I i)] {x : ∀ i, I i} (h : ∀ _i : S, False) :
    Fast S x :=
  ⟨⟨.input,fun i => (h i).elim,Tiny.const S 1⟩,tiny_iff.mpr ⟨0,fun i => (h i).elim⟩⟩

theorem Map.val (n : S → ℕ) : Map S (fun i => (@Fin.val (n i))) :=
  ⟨fun _ _ hj => hj.val.fast⟩

theorem Lists.naturals (u : FastNat S n) : Lists S n (fun i => List.range (n i)) := by
  simpa only [List.map_coe_finRange] using (Lists.range u).map (Map.val n)

theorem Map.here {I J : S → Type} [∀ i, Key (I i)] [∀ i, Key (J i)]
    (v : ∀ i, I i → J i) (h : ∀ i, ∀ x, code (v i x) = code x) : Map S v := by
  constructor
  intro T r l x hx
  refine ⟨?_,?_⟩
  · simpa only [h] using hx.quick
  · simpa only [width,h] using hx.bound

theorem Order.here {I J : S → Type} [∀ i, Key (I i)] [∀ i, Key (J i)]
    (v : ∀ i, I i ≃ J i) (h : ∀ i, ∀ x, code (v i x) = code x) : Order S v := by
  refine ⟨Map.here _ h,Map.here _ ?_⟩
  intro i x
  exact ((congrArg code ((v i).apply_symm_apply x)).symm.trans (h i _)).symm

end UnitaryQFT.Preprocessing.Wired.Printer
