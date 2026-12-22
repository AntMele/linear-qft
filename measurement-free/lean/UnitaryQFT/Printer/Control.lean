import UnitaryQFT.Printer.Elementary

/-! Controlling a template inserts a leading wire and reserves one last wire. Every old address increases by one. The gate expansion uses a single scan. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


open Listing.Control
variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}

theorem Lists.frontOne {j : ∀ i, Gate (m i+a i)} (u : Fast S j)
    (fm : FastNat S m) (fa : FastNat S a) :
    Lists S (fun _ => 75) (fun i => Control.single (front (m i) (a i)) (j i)) := by
  have hf : Fast S (fun i => (front (m i) (a i)).flag) := Fast.byValue (.const S 0)
  have ht : Fast S (fun i => (front (m i) (a i)).temp) :=
    Fast.byValue ((FastNat.const S 1).add (fm.add fa))
  have hd : Map S (fun i => ⇑(front (m i) (a i)).data) := by
    constructor
    intro T r l x hx
    exact Fast.byValue ((FastNat.const T 1).add hx.val)
  apply Lists.readGate u
  · intro T r l x hx he
    simp only [he,Control.single]
    exact (Lists.ch (hf.pull l) (hd.on l hx)
      (fun i => (front _ _).control (x i))).mono (by simp)
  · intro T r l x hx he
    simp only [he,Control.single]
    exact Lists.ct (hf.pull l) (hd.on l hx) (ht.pull l) _ _ _
  · intro T r l x y hx hy hd' he
    simp only [he,Control.single]
    apply Lists.mono (g:=fun _ => 37) _ (by simp)
    exact Lists.toff (hf.pull l) (hd.on l hx) (hd.on l hy) _ _ _

theorem Lists.controlled {gs : ∀ i, List (Gate (m i+a i))} (u : Lists S g gs)
    (fm : FastNat S m) (fa : FastNat S a) :
    Lists S (fun i => 75*g i)
      (fun i => withControl (n:=m i) (w:=a i) (gs i)) := by
  apply Lists.mono (g:=fun i => g i*75) _ (fun i => (mul_comm ..).le)
  exact u.flatMap (F:=fun i => Control.single (front (m i) (a i))) (FastNat.const S 75)
    fun t _ h => Lists.frontOne h (fm.pull t) (fa.pull t)

theorem orderFlag (u : Order S e) : Order S (fun i => flagOrder (e i)) :=
  (orderBool S).join u (FastNat.const ..)

theorem Generates.conditional (u : Generates S g c) (v : Order S e) (fm : FastNat S m) :
    Generates S (fun i => 76*g i+1) (fun i => Wired.conditional (e i) (c i)) := by
  apply Generates.mono (g:=fun i => 75*g i) _ (fun i => by dsimp only;omega)
  exact Generates.literal (orderFlag v) ((FastNat.const S 1).add fm) u.aux.succ
    ((u.compile v fm).controlled fm u.aux)

theorem Generates.hgate (S : Frame) :
    Generates S (fun _ => 1) (fun _ => Wired.hgate) :=
  Generates.literal (orderBool S) (.const S 1) (.const S 0) (Lists.spread (.const S 1))

theorem Generates.mark (u : Generates S g c) (v : Order S e) (fm : FastNat S m) :
    Generates S (fun i => 76*g i+3) (fun i => Wired.mark (e i) (c i)) := by
  let z := (Generates.hgate S).left A
  exact ((z.seq (u.conditional v fm)).seq z).mono (by intro;omega)

end UnitaryQFT.Preprocessing.Wired.Printer
