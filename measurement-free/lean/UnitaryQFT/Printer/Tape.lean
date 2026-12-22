import UnitaryQFT.Printer.Orders

/-! A printed tape records all the entries, in order, and bounds the largest integer field of any entry. Reversing a tape and concatenating tapes use explicit scans. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

def encode {α : Type} [Key α] (l : List α) := Cell.tape (l.map code)

structure Lists (S : Frame) {A : S → Type} [∀ i, Key (A i)]
    (g : S → ℕ) (l : ∀ i, List (A i)) : Prop where
  program : Builds S g (fun i => encode (l i))
  bound : ∀ i, (l i).length ≤ g i
  fields : ∃ d, ∀ i, ∀ a ∈ l i, width a ≤ units S d i

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}
variable {l t : ∀ i, List (A i)}

theorem Lists.mono (a : Lists S g l) (h : ∀ i, g i ≤ b i) : Lists S b l :=
  ⟨a.program.mono h,fun i => (a.bound i).trans (h i),a.fields⟩

theorem Lists.pull (a : Lists S g l) (h : Along T S r) :
    Lists T (fun i => g (r i)) (fun i => l (r i)) := by
  obtain ⟨d,hf⟩ := a.fields
  refine ⟨a.program.pull h,fun i => a.bound (r i),d,fun i x hx => ?_⟩
  simpa only [units,h.scale] using hf (r i) x hx

theorem Lists.empty (S : Frame) (A : S → Type) [∀ i, Key (A i)] :
    Lists S (fun _ => 0) (fun i => ([] : List (A i))) :=
  ⟨⟨.empty,fun _ => rfl,Budget.const S _ 1⟩,fun _ => le_rfl,0,by simp⟩

theorem Lists.single (a : Fast S u) : Lists S (fun _ => 1) (fun i => [u i]) := by
  obtain ⟨c,hc,tc⟩ := a.quick
  obtain ⟨d,hf⟩ := tiny_iff.mp a.bound
  refine ⟨⟨.single c,fun i => ?_,tc.inc.scale _⟩,fun _ => le_rfl,d,?_⟩
  · exact congrArg (fun x => Cell.tape [x]) (hc i)
  · simpa only [List.mem_singleton,forall_eq] using hf

theorem Lists.append (a : Lists S g l) (b : Lists S h t) :
    Lists S (fun i => g i+h i) (fun i => l i ++ t i) := by
  obtain ⟨c,hc,tc⟩ := a.program
  obtain ⟨d,hd,td⟩ := b.program
  obtain ⟨e,he⟩ := a.fields
  obtain ⟨f,hf⟩ := b.fields
  have ha (i : S) : g i ≤ g i+h i := Nat.le_add_right ..
  have hb (i : S) : h i ≤ g i+h i := Nat.le_add_left ..
  refine ⟨⟨.append c d,fun i => ?_,?_⟩,fun i => ?_,max e f,?_⟩
  · change Cell.tape ((Out S c i).list ++ (Out S d i).list) = _
    rw [hc,hd]
    simp only [encode,Cell.list_tape,List.map_append]
  · apply (((tc.mono ha).add (td.mono hb)).add (Budget.same (g:=fun i => g i+h i)
      (x:=g) ha).inc).le
    intro i
    change Time S c i + Time S d i + ((Out S c i).list.length+1) ≤ _
    rw [hc]
    simp only [encode,Cell.list_tape,List.length_map]
    exact Nat.add_le_add_left (Nat.succ_le_succ (a.bound i)) _
  · rw [List.length_append]
    exact Nat.add_le_add (a.bound i) (b.bound i)
  · intro i x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (he i _ hx).trans (units.mono (le_max_left ..) _)
    · exact (hf i _ hx).trans (units.mono (le_max_right ..) _)

theorem Lists.reverse (a : Lists S g l) : Lists S g (fun i => (l i).reverse) := by
  obtain ⟨c,hc,tc⟩ := a.program
  obtain ⟨d,hf⟩ := a.fields
  refine ⟨⟨.rev c,fun i => ?_, (tc.add (Budget.id S g).inc).le (fun i => ?_)⟩,?_,d,?_⟩
  · change Cell.tape (Out S c i).list.reverse = _
    rw [hc]
    simp only [encode,Cell.list_tape,List.map_reverse]
  · change Time S c i + ((Out S c i).list.length+1) ≤ _
    rw [hc]
    simp only [encode,Cell.list_tape,List.length_map]
    exact Nat.add_le_add_left (Nat.succ_le_succ (a.bound i)) _
  · simpa only [List.length_reverse] using a.bound
  · simpa only [List.mem_reverse] using hf

end UnitaryQFT.Preprocessing.Wired.Printer
