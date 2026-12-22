import UnitaryQFT.Printer.Map
import UnitaryQFT.Logic.Index

/-! The basic wire orders need only arithmetic on the component indices. In particular neither direction of an array reshaping requires searching a list. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit

variable {S T U : Frame} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  [∀ i, Key (I i)] [∀ i, Key (J i)] {u : ∀ i, A i} {v : ∀ i, B i}
  {φ : ∀ i, A i → B i} {ψ : ∀ i, B i → D i} {e : ∀ i, A i ≃ B i} {d : ∀ i, B i ≃ D i}
variable {m n : S → ℕ}

instance : Key (Pos Bool) := inferInstanceAs (Key Unit)
instance : Key (Pos Unit) := inferInstanceAs (Key Empty)
instance (n : ℕ) : Key (Pos (Word n)) := inferInstanceAs (Key (Fin n))
instance {α β : Type} [Reg α] [Reg β] [Key (Pos α)] [Key (Pos β)] :
    Key (Pos (α × β)) := inferInstanceAs (Key (Pos α ⊕ Pos β))
instance {α ι : Type} [Reg α] [Fintype ι] [DecidableEq ι] [Key ι] [Key (Pos α)] :
    Key (Pos (ι → α)) := inferInstanceAs (Key (ι × Pos α))

theorem orderFinSum (hm : FastNat S m) (n : S → ℕ) :
    Order S (fun i => (finSumFinEquiv : Fin (m i) ⊕ Fin (n i) ≃ Fin (m i + n i))) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro T r h z hz
    apply hz.either
    · intro U q k a ha he
      simp only [he,finSumFinEquiv_apply_left]
      exact Fast.byValue ha.val
    · intro U q k a ha he
      simp only [he,finSumFinEquiv_apply_right]
      exact Fast.byValue ((hm.pull (h.comp k)).add ha.val)
  · intro T r h z hz
    apply Fast.branch (P:=fun i => (z i).val < m (r i)) (hz.val.lt (hm.pull h))
    · intro U q k hq
      let v (i : U) : Fin (m (r (q i))) := ⟨(z (q i)).val,hq i⟩
      have hv : Fast U v := Fast.byValue (hz.val.pull k)
      have he (i : U) : z (q i) = Fin.castAdd (n (r (q i))) (v i) := rfl
      simp only [he,finSumFinEquiv_symm_apply_castAdd]
      exact hv.inl _
    · intro U q k hq
      let v (i : U) : Fin (n (r (q i))) :=
        ⟨(z (q i)).val - m (r (q i)),by specialize hq i; have := (z (q i)).isLt; omega⟩
      have hv : Fast U v :=
        Fast.byValue ((hz.val.pull k).sub (hm.pull (h.comp k)))
      have he (i : U) : z (q i) = Fin.natAdd (m (r (q i))) (v i) := by
        apply Fin.ext
        exact (Nat.add_sub_of_le (le_of_not_gt (hq i))).symm
      simp only [he,finSumFinEquiv_symm_apply_natAdd]
      exact hv.inr _

theorem orderFinProd (m : S → ℕ) (hn : FastNat S n) :
    Order S (fun i => (finProdFinEquiv : Fin (m i) × Fin (n i) ≃ Fin (m i * n i))) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro T r h z hz
    exact Fast.byValue (hz.snd.val.add ((hn.pull h).mul hz.fst.val))
  · intro T r h z hz
    exact Fast.pair (Fast.byValue (hz.val.div (hn.pull h))) (Fast.byValue (hz.val.mod (hn.pull h)))

theorem orderOne (S : Frame) : Order S (fun _ => finOneEquiv) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro T r h z hz
    exact Fast.trivial _
  · intro T r h z hz
    exact Fast.byValue (FastNat.const T 0)

theorem orderCongr (h : ∀ i, m i = n i) :
    Order S (fun i => finCongr (h i)) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩ <;> intro T r hr z hz <;> exact Fast.byValue hz.val

theorem orderWord (n : S → ℕ) :
    Order S (fun i => wordOrder (n i)) := Order.refl S _

theorem orderBool (S : Frame) : Order S (fun _ => boolOrder) := (orderOne S).symm

theorem Order.join {e : ∀ i, A i ≃ Fin (m i)} {d : ∀ i, B i ≃ Fin (n i)}
    (a : Order S e) (b : Order S d) (hm : FastNat S m) :
    Order S (fun i => (Equiv.sumCongr (e i) (d i)).trans finSumFinEquiv) :=
  (a.sum b).trans (orderFinSum hm n)

theorem Order.arr {e : ∀ i, Fin (m i) ≃ A i} {d : ∀ i, B i ≃ Fin (n i)}
    (a : Order S e) (b : Order S d) (hn : FastNat S n) :
    Order S (fun i => (Equiv.prodCongr (e i).symm (d i)).trans finProdFinEquiv) :=
  (a.symm.prod b).trans (orderFinProd m hn)

structure Indexing (S : Frame) {I : S → Type} [∀ i, Key (I i)] (e : ∀ i, Index (I i)) : Prop where
  count : FastNat S (fun i => (e i).count)
  order : Order S (fun i => (e i).name)

variable {j : ∀ i, Index (I i)} {k : ∀ i, Index (J i)}

theorem Indexing.pull (a : Indexing S j) (h : Along T S r) :
    Indexing T (fun i => j (r i)) := ⟨a.count.pull h,a.order.pull h⟩

theorem Indexing.fin (a : FastNat S n) :
    Indexing S (fun i => Index.fin (n i)) := ⟨a,Order.refl _ _⟩

theorem Indexing.sum (a : Indexing S j) (b : Indexing S k) :
    Indexing S (fun i => (j i).sum (k i)) :=
  ⟨a.count.add b.count,(orderFinSum a.count _).symm.trans (a.order.sum b.order)⟩

theorem Indexing.prod (a : Indexing S j) (b : Indexing S k) :
    Indexing S (fun i => (j i).prod (k i)) :=
  ⟨a.count.mul b.count,(orderFinProd _ b.count).symm.trans (a.order.prod b.order)⟩

end UnitaryQFT.Preprocessing.Wired.Printer
