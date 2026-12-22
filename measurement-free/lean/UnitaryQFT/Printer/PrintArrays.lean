import UnitaryQFT.Printer.SixArguments

/-! To apply the same circuit to an array, we enumerate the rows and compute both argument addresses from each index. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}
open Arguments
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {φ : ∀ i, Plan (A i) (V (I i) (s i))} {ψ : ∀ i, Plan (A i) (V (I i) (s i))}
variable {O : S → Type} [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)]
    [∀ i, Key (O i)] {o : ∀ i, Index (O i)}
    {L : ∀ i, Net (I i ⊕ I i) (J i)} {M N : ∀ i, Net (J i) (O i)}
    {w₁ : ∀ i, Plan (A i) (V (J i) (s i))} {w₂ : ∀ i, Plan (A i) (V (K i) (s i))}
    {w₃ : ∀ i, Read (A i) (O i → Bool)} {l : S → ℕ} {y : ∀ i, Circuit (Shift (s i))}

theorem Generates.withWork {e : ∀ i, Pos (B i) ≃ Fin (b i)}
    {r : ∀ i, Circuit (A i × B i)} {x : ∀ i, Circuit (B i)}
    (z : Generates S g r) (y : Generates S h x) (t : Order S e) (fb : FastNat S b) :
    Generates S (fun i => 8*g i+h i+b i)
      (fun i => Wired.select (e i) (r i) (x i)) :=
  ((z.around (y.right A)).hide t fb).mono (by intro i; omega)

theorem Generates.pulled {e : ∀ i, Pos (B i) ≃ Fin (b i)}
    {r : ∀ i, Read (A i) (B i)} {x : ∀ i, Circuit (B i)}
    (y : Generates S h x) (t : Order S e) (fb : FastNat S b) (p : Map S r) :
    Generates S (fun i => h i+49*b i) (fun i => pullList (e i) (r i) (x i)) :=
  ((Generates.copy t fb p).withWork y t fb).mono (by intro i; omega)

theorem Generates.productList {e : ∀ i, Pos (B i) ≃ Fin (b i)}
    {r : ∀ i, Fin (k i) → Read (A i) (B i)} {x : ∀ i, Circuit (B i)}
    (y : Generates S h x) (fh : FastNat S h) (fk : FastNat S k) (t : Order S e)
    (fb : FastNat S b)
    (p : ∀ {T : Frame} {f : T → S}, Along T S f → ∀ {j : ∀ i, Fin (k (f i))},
      Fast T j → Map T (fun i => r (f i) (j i))) :
    Generates S (fun i => k i*(h i+49*b i))
      (fun i => Wired.productList (k i) (e i) (r i) (x i)) := by
  unfold Wired.productList
  apply Generates.pool fk ((((FastNat.const S 0).add y.aux).add (.const S 0)).add fb)
    (fh.add ((FastNat.const S 49).mul fb))
  exact fun a _ j => (y.pull a).pulled (t.pull a) (fb.pull a) (p a j)

theorem Generates.wordLayer (c : Generates S g y) (fg : FastNat S g) (fs : FastNat S s)
    (e : Indexing S u) :
    Generates S (fun i => (u i).count*(g i+98*s i))
      (fun i => Wired.layer (u i).name (y i)) := by
  have E : (fun i => (u i).count*(g i+98*s i)) =
      (fun i => (u i).count*(g i+49*(s i+s i))) := by funext i; ring
  rw [E]
  unfold Wired.layer
  apply c.productList fg e.count (orderFinSum fs _) (fs.add fs)
  intro T r l j hj
  have W := e.order.go.on l hj
  constructor
  intro U f d k hk
  apply hk.either
  · intro V q b t ht he
    simp only [he,Wired.cell]
    exact (((W.pull (d.comp b)).pair ht).inl _).inr _
  · intro V q b t ht he
    simp only [he,Wired.cell]
    exact (((W.pull (d.comp b)).pair ht).inr _).inr _

theorem Generates.wordLayers (c : Generates S g y) (fg : FastNat S g) (fs : FastNat S s)
    (e : Indexing S u) (f : Indexing S v) (j : Indexing S z) :
    Generates S (fun i => ((u i).count+(v i).count+(z i).count)*(g i+98*s i))
      (fun i => Wired.layers (u i).name (v i).name (z i).name (y i)) := by
  have Q := ((c.wordLayer fg fs f).right (fun i => Input (I i) (s i))).seq
    ((c.wordLayer fg fs e).left (fun i => Input (J i) (s i)))
  exact (((c.wordLayer fg fs j).right (fun i => Input (I i) (s i) × Input (J i) (s i))).seq
    (Q.left (fun i => Input (K i) (s i)))).mono (by intro i; ring_nf; exact le_rfl)

end UnitaryQFT.Preprocessing.Wired.Printer
