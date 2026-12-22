import UnitaryQFT.Printer.Threshold
import UnitaryQFT.Printer.Scatter
import UnitaryQFT.Printer.Boolean

/-! Word arithmetic prints the same lists as the executable plans. The comparison reduces to a bit-length test even when the threshold exceeds the word. -/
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

open BitPlans
variable {I J L : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (L i)]

theorem Map.branch {X Y : S → Type} [∀ i, Key (X i)] [∀ i, Key (Y i)] {f : ∀ i, X i → Y i}
    {P : S → Prop} [DecidablePred P] (v : Test S P)
    (u : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) → Map T (fun i => f (r i)))
    (w : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) → Map T (fun i => f (r i))) :
    Map S f := by
  constructor
  intro T q h j hj
  apply Fast.branch (P:=fun i => P (q i)) (FastNat.pull v h)
  · intro U r l hl
    exact (u (h.comp l) hl).app (hj.pull l)
  · intro U r l hl
    exact (w (h.comp l) hl).app (hj.pull l)

namespace Codes
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u v : ∀ i, A i → Word (n i)} {x : ∀ i, Code (u i) (g i)} {y : ∀ i, Code (v i) (h i)}

omit [∀ i, DecidableEq (I i)] in
theorem sumRead {j : ∀ i, Index (I i)} {l : ∀ i, I i → A i → Word (n i)}
    {t : ∀ i, I i → Read (A i) (Word (n i))}
    (fn : FastNat S n) (w : Indexing S j)
    (z : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {k : ∀ i, I (r i)},
       Fast T k → Map T (fun i => t (r i) (k i))) (p : ∀ i k, Reads (t i k) (l i k)) :
    Codes S (fun i => Code.sumRead (j i) (p i)) := by
  unfold Codes Code.sumRead
  refine Plans.mono (Plans.chain (Plans.distribute fn w (Map.const _ (Fast.trivial S)) z)
    (Plans.fromRead (orderWord _) fn ?_) (orderSingle n) fn) ?_
  · exact ⟨fun _ _ h => ((Fast.trivial _).pair h).inr _⟩
  · intro i
    omega

theorem addition (fn : FastNat S n) : Codes S (fun i => Code.addition (n i)) := by
  unfold Code.addition
  apply Codes.weaken
  apply Codes.same
  apply Codes.sumRead fn (Indexing.fin (FastNat.const S 2))
  intro T r l j hj
  apply Map.branch (P:=fun i => (j i).val = 0) (hj.val.eq (.const T 0))
  · intro U q z h
    have e (i : U) : j (q i) = 0 := Fin.ext (h i)
    simp only [e]
    exact ⟨fun _ _ ht => (ht.inl _).inr _⟩
  · intro U q z h
    have e (i : U) : j (q i) = 1 := Fin.ext (by have := h i; change _ = 1; omega)
    simp only [e]
    exact ⟨fun _ _ ht => (ht.inr _).inr _⟩

theorem plus (a : Codes S x) (b : Codes S y) (fn : FastNat S n) :
    Codes S (fun i => (x i).plus (y i)) :=
  ((a.both b).thenDo (addition fn) ((orderWord n).join (orderWord n) fn)
    (fn.add fn)).plan.mono (by intro i; omega)

theorem negation (fn : FastNat S n) : Codes S (fun i => Code.negation (n i)) :=
  (Plans.clean (Generates.subtract fn)).mono (by intro i; omega)

theorem minus (a : Codes S x) (b : Codes S y) (fn : FastNat S n) :
    Codes S (fun i => (x i).minus (y i)) :=
  (a.plus (b.thenDo (negation fn) (orderWord n) fn) fn).plan.mono (by intro i; omega)

theorem constant (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.constant (A i) (n i) (m i)) := by
  unfold Code.constant
  unfold Codes
  apply Plans.fromRead (orderWord n) fn
  exact ⟨fun t _ j => (FastNat.bool ((fm.pull t).digit j.val)).inl _⟩

theorem liftWidth (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.liftWidth (n i) (m i)) := by
  unfold Code.liftWidth
  unfold Codes
  apply Plans.fromRead (orderWord m) fm
  constructor
  intro T r t j hj
  apply Fast.branch (P:=fun i => (j i).val < n (r i)) (hj.val.lt (fn.pull t))
  · intro U q h he
    simp only [he,dif_pos]
    apply Fast.inr
    exact Fast.byValue (hj.pull h).val
  · intro U q h he
    simp only [he]
    exact (Fast.constant U false).inl _

theorem ltConst (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.ltConst (n i) (m i)) := test fn fm (Fast.constant S false)

theorem leConst (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.leConst (n i) (m i)) := test fn fm (Fast.constant S true)

theorem isZero (fn : FastNat S n) : Codes S (fun i => Code.isZero (n i)) :=
  leConst fn (FastNat.const S 0)

theorem eqConst (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.eqConst (n i) (m i)) :=
  ((leConst fn fm).meet (ltConst fn fm).inv).plan.mono (by intro i; omega)
end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
