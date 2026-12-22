import UnitaryQFT.Printer.Dimensions

/-! A small Fourier circuit and the phase selector share one work register after repacking. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
  {u : S → Calibration.Cuts} {gs : ∀ i, List (Gate (s i+w i+a i))}

structure CutAccess (S : Frame) (u : S → Calibration.Cuts) : Prop where
  a : FastNat S (fun i => (u i).a)
  b : FastNat S (fun i => (u i).b)
  c : FastNat S (fun i => (u i).c)

theorem CutAccess.pull (q : CutAccess S u) (l : Along T S r) :
    CutAccess T (u ∘ r) := ⟨q.a.pull l,q.b.pull l,q.c.pull l⟩

theorem CutAccess.flags (q : CutAccess S u) (fm : FastNat S m) :
    Codes S (fun i => Layer.flags (u i) (m i)) := by
  have E := Codes.ltConst fm q.b
  unfold Layer.flags
  apply Codes.weaken
  exact ((Codes.fixed (Fast.fixed S false) (fun i => Word (m i))).both
    (E.choose (Codes.ltConst fm q.a).inv (Codes.ltConst fm q.c).inv)).both E.inv

theorem CutAccess.tune (q : CutAccess S u) (fm : FastNat S m) :
    Generates S (fun i => 2000010*(m i+1)) (fun i => Layer.tune (u i) (m i)) := by
  have E := (q.flags fm).plan.use (Generates.readFlag S) (orderFlags S) (.const S 3)
  have V := Generates.mix fm
  exact ((V.seq E).seq V.adj).mono (by intro i; omega)

theorem Order.packing (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    {o : ∀ i, Pos (B i) ≃ Fin (b i)} {d : ∀ i, Pos (D i) ≃ Fin (w i)}
    (z : Order S o) (v : Order S d) (fb : FastNat S b) :
    Order S (fun i => Layer.packing (A i) (o i) (d i)) :=
  (orderAssoc S _ _ _).trans ((Order.refl _ _).sum (z.join v fb))

theorem Order.seed (fs : FastNat S s) (fw : FastNat S w) (a : S → ℕ) :
    Order S (fun i => Layer.seedOrder (s i) (w i) (a i)) :=
  (orderFinSum fs w).join (orderWord a) (fs.add fw)

theorem Generates.seed (fs : FastNat S s) (fw : FastNat S w) (fa : FastNat S a)
    (l : Lists S g gs) : Generates S g (fun i => Layer.seed (gs i)) :=
  Generates.literal (a:=fun _ => 0) (Order.seed fs fw a)
    ((fs.add fw).add fa) (.const S 0) l

theorem Generates.tuned (fs : FastNat S s) (fw : FastNat S w) (fa : FastNat S a)
    (fm : FastNat S m) (l : Lists S g gs) (q : CutAccess S u) :
    Generates S (fun i => g i+2000010*(m i+1))
      (fun i => Layer.tuned (gs i) (u i) (m i)) := by
  have V := ((Generates.seed fs fw fa l).left (fun i => Word (m i))).seq
    ((q.tune fm).right (fun i => (Word (s i) × Word (w i)) × Word (a i)))
  unfold Layer.tuned
  apply Generates.view _ (Order.packing (B:=fun i => Word (w i))
    (D:=fun i => Word (a i+m i)) (fun i => Word (s i)) (orderWord _) (orderWord _) fw).go
  exact V.view (Order.packing (B:=fun i => Word (a i)) (D:=fun i => Word (m i))
    (fun i => Word (s i) × Word (w i)) (orderWord _) (orderWord _) fa).go

end UnitaryQFT.Preprocessing.Wired.Printer
