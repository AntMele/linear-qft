import UnitaryQFT.Printer.Remap

/-! A placement supplies two explicitly computed address maps. The auxiliary wires of a sequential composition are contiguous slices, and a hidden register uses one more such slice. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


structure Placed (S : Frame) {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    {n a : S → ℕ} (p : ∀ i, Place (A i) (n i) (a i)) : Prop where
  data : Map S (fun i => (p i).data)
  aux : Map S (fun i => ⇑(p i).aux)

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}

theorem Placed.pull (v : Placed S p) (t : Along T S r) : Placed T (fun i => p (r i)) :=
  ⟨v.data.pull t,v.aux.pull t⟩

theorem Placed.initial (w : Order S e) (fm : FastNat S m) (a : S → ℕ) :
    Placed S (fun i => Preprocessing.initial (e i) (a i)) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro T r t j hj
    exact Fast.byValue (w.go.on t hj).val
  · intro T r t j hj
    exact Fast.byValue ((fm.pull t).add hj.val)

theorem Placed.fst {p : ∀ i, Place (A i) (n i) (a i+b i)}
    (v : Placed S p) : Placed S (fun i => Wired.fst (a:=a i) (b:=b i) (p i)) := by
  refine ⟨v.data,⟨?_⟩⟩
  intro T r h j hj
  exact v.aux.on h (u:=fun i => Fin.castAdd (b (r i)) (j i)) (Fast.byValue hj.val)

theorem Placed.snd {p : ∀ i, Place (A i) (n i) (a i+b i)}
    (v : Placed S p) (u : FastNat S a) :
    Placed S (fun i => Wired.snd (a:=a i) (b:=b i) (p i)) := by
  refine ⟨v.data,⟨?_⟩⟩
  intro T r h j hj
  exact v.aux.on h (u:=fun i => Fin.natAdd (a (r i)) (j i))
    (Fast.byValue ((u.pull h).add hj.val))

theorem Placed.take (v : Placed S p) (t : ∀ i, b i ≤ a i) :
    Placed S (fun i => (p i).take (t i)) := by
  refine ⟨v.data,⟨?_⟩⟩
  intro T r h j hj
  exact v.aux.on h (u:=fun i => Fin.castLE (t (r i)) (j i)) (Fast.byValue hj.val)

theorem Placed.slice (v : Placed S p) (fb : FastNat S b) (fk : FastNat S k)
    (t : ∀ i, k i*b i+b i ≤ a i) :
    Placed S (fun i => Wired.slice (p i) (b i) (k i) (t i)) := by
  refine ⟨v.data,⟨?_⟩⟩
  intro T r h j hj
  exact v.aux.on h (u:=fun i => Fin.castLE (t (r i))
    (Fin.natAdd (k (r i)*b (r i)) (j i))) (Fast.byValue (((fk.mul fb).pull h).add hj.val))

theorem Placed.rename {w : ∀ i, Pos (B i) ≃ Pos (A i)} (v : Placed S p)
    (u : Map S (fun i => ⇑(w i))) :
    Placed S (fun i => (p i).rename (w i)) := ⟨u.thenMap v.data,v.aux⟩

theorem Placed.left {p : ∀ i, Place (A i × B i) (n i) (a i)} (v : Placed S p) :
    Placed S (fun i => (p i).left) := by
  refine ⟨⟨?_⟩,v.aux⟩
  intro T r h j hj
  exact v.data.on h (u:=fun i => Sum.inl (j i)) (hj.inl _)

theorem Placed.extend {p : ∀ i, Place (A i) (n i) (a i+b i)}
    {w : ∀ i, Pos (B i) ≃ Fin (b i)} (v : Placed S p)
    (u : FastNat S a) (l : Map S (fun i => ⇑(w i))) :
    Placed S (fun i => Wired.extend (w i) (p i)) :=
  ⟨v.data.elim (l.thenMap (v.snd u).aux),v.fst.aux⟩

theorem Placed.embed (v : Placed S p) (w : Order S e) (fm : FastNat S m) :
    Map S (fun i => ⇑(Wired.embed (e i) (p i))) :=
  (orderFinSum fm a).back.thenMap ((w.back.thenMap v.data).elim v.aux)

end UnitaryQFT.Preprocessing.Wired.Printer
