import UnitaryQFT.Printer.Composition

/-! At iteration j the auxiliary addresses start at j times the stride. This calculation takes the same program for every j. -/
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

theorem map_chunks {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (u : β → γ) (h : ∀ i, (f i).map u = g i) :
    (l.flatMap f).map u = l.flatMap g := by
  rw [List.map_flatMap]
  exact congrArg (fun w => l.flatMap w) (funext h)

theorem Generates.pool {f : ∀ i, Fin (k i) → Circuit (A i)}
    (fk : FastNat S k) (fb : FastNat S b) (fg : FastNat S g)
    (t : ∀ i j, (f i j).aux ≤ b i)
    (a : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, Fin (k (r i))}, Fast T j →
      Generates T (fun i => g (r i)) (fun i => f (r i) (j i))) :
    Generates S (fun i => k i*g i) (fun i => Wired.pool (b i) (k i) (f i) (t i)) := by
  have hn (i : S) (j : Fin (k i)) : Natural (f i j) :=
    (a (Along.entry (S:=S) (fun i => List.finRange (k i))) (Lists.range fk).entry).natural
      ⟨i,j,List.mem_finRange j⟩
  refine ⟨fk.mul fb,?_,?_⟩
  · intro i n m p q e he
    dsimp only [Wired.pool]
    apply map_chunks
    intro j
    exact hn i j ((he.slice _).take _)
  · intro T r h n p hp
    dsimp only [Wired.pool]
    apply (Lists.range (fk.pull h)).flatMap (fg.pull h)
    intro U q w j hj
    have hc := a (h.comp w) hj
    apply hc.emit (Along.id U)
    apply Placed.take
    exact (hp.pull w).slice (fb.pull (h.comp w)) hj.val _

theorem Generates.branch {P : S → Prop} [DecidablePred P] (t : Test S P)
    (u : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) →
      Generates T (fun i => g (r i)) (fun i => c (r i)))
    (v : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) →
      Generates T (fun i => g (r i)) (fun i => c (r i))) : Generates S g c := by
  have ha := u (Along.restrict S P) (fun i => i.property)
  have hb := v (Along.restrict S (fun i => ¬P i)) (fun i => i.property)
  refine ⟨FastNat.split t ha.aux hb.aux,?_,?_⟩
  · intro i
    by_cases h : P i
    · exact ha.natural ⟨i,h⟩
    · exact hb.natural ⟨i,h⟩
  · intro T r h n p hp
    apply Lists.branch (P:=fun i => P (r i)) (FastNat.pull t h)
    · intro U q l hl
      exact (u (h.comp l) hl).emit (Along.id U) (hp.pull l)
    · intro U q l hl
      exact (v (h.comp l) hl).emit (Along.id U) (hp.pull l)

end UnitaryQFT.Preprocessing.Wired.Printer
