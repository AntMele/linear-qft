import UnitaryQFT.Printer.Codes
import UnitaryQFT.BitPlans.Compare

/-! The threshold test compares bit lengths before generating any individual digit. It never forms the possibly long integer two to the register width. -/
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
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {f : ∀ i, A i → B i} {l : ∀ i, A i → D i} {v : ∀ i, B i → D i}
  {z : ∀ i, Code (f i) (g i)} {w : ∀ i, Code (l i) (h i)} {t : ∀ i, Code (v i) (h i)}
  {e₁ : ∀ i, Pos (B i) ≃ Fin (b i)} {e₂ : ∀ i, Pos (D i) ≃ Fin (d i)}
  {e₀ : ∀ i, Pos (A i) ≃ Fin (a i)}

theorem FastNat.branch {P : S → Prop} [DecidablePred P] (t : Test S P)
    (u : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) → FastNat T (fun i => m (r i)))
    (v : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) → FastNat T (fun i => m (r i))) :
    FastNat S m :=
  FastNat.split t (u (Along.restrict S P) (fun i => i.property))
    (v (Along.restrict S (fun i => ¬P i)) (fun i => i.property))

theorem FastNat.ltTwo (u : FastNat S m) (v : FastNat S n) :
    Test S (fun i => m i < 2 ^ n i) := by
  have he (i : S) : (m i < 2 ^ n i) = (Nat.clog 2 (m i+1) ≤ n i) :=
    propext (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).symm
  simpa only [Test,he] using (((FastNat.const S 2).clog u.succ).le v)

theorem Generates.compare {l o : S → Bool} {v : ∀ _i : S, ℕ → Bool}
    (fm : FastNat S m) (x : Fast S l) (y : Fast S o) (t : Map S v) :
    Generates S (fun i => 441*m i+65) (fun i => Wired.compare (m i) (l i) (o i) (v i)) :=
  (Generates.literal (orderWord m) fm fm.succ (Lists.compare fm x y t)).mono
    (by intro i; omega)

theorem Generates.nzSign (u : FastNat S m) :
    Generates S (fun i => 441*m i+65) (fun i => Wired.nzSign (m i)) :=
  Generates.compare u (Fast.constant S true) (Fast.constant S true)
    (Map.const _ (Fast.constant S false))

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Generates.whenSet (u : Generates S g c) (v : Generates S h x) (w : Order S e)
    (fm : FastNat S m) :
    Generates S (fun i => 76*h i+608*g i+26) (fun i => Wired.whenSet (e i) (c i) (x i)) :=
  ((((u.mark w fm).around (v.conditional w fm)).view (Map.flipSum S _ _)).hide
    (orderBool S) (.const S 1)).mono (by intro i; omega)

omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem Codes.branch {P : S → Prop} [DecidablePred P] (b : Test S P)
    (u : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) → Codes T (fun i => z (r i)))
    (v : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) → Codes T (fun i => z (r i))) :
    Codes S z :=
  ⟨FastNat.branch b (fun l h => (u l h).plan.extra) (fun l h => (v l h).plan.extra),
    Generates.branch b (fun l h => (u l h).plan.code) (fun l h => (v l h).plan.code)⟩

theorem Codes.test {q : S → Bool} (u : FastNat S m) (v : FastNat S n) (w : Fast S q) :
    Codes S (fun i => Code.test (m i) (n i) (q i)) := by
  apply Codes.branch (P:=fun i => n i < 2^m i) (v.ltTwo u)
  · intro T r l hr
    simp only [Code.test,hr,dif_pos]
    have a : Map T (fun i => (n (r i)).testBit) :=
      ⟨fun h _ j => FastNat.bool ((v.pull (l.comp h)).digit j.nat)⟩
    have d := Generates.compare (u.pull l) (w.pull l) (Fast.constant T false) a
    exact (Plans.clean ((d.mark (orderWord _) (u.pull l)).view
      (Map.flipSum T _ _))).mono (by intro i; omega)
  · intro T r l hr
    simp only [Code.test,hr]
    exact (Codes.fixed (Fast.constant T true) (fun i => Word (m (r i)))).plan.mono
      (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
