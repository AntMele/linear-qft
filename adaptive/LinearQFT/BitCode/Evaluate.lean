import LinearQFT.BitCode.PairStream
import LinearQFT.BitCode.Carry

/-! Compute the interleaved bits of two affine forms using two finite carries. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Affine
open Stream
variable {Q : Type} (V : Q → Pair)

abbrev State := Σ q, (V q).1.Carry × (V q).2.Carry

def device : Device Q (State V) where
  tag t := t.1
  next t x y := ⟨t.1,(V t.1).1.advance t.2.1 x y,(V t.1).2.advance t.2.2 x y⟩
  fst t x y := (V t.1).1.digitAt t.2.1 x y
  snd t x y := (V t.1).2.digitAt t.2.2 x y
  keep _ _ _ := rfl

def beginAt (q : Q) : State V := ⟨q,(V q).1.initial,(V q).2.initial⟩

theorem evaluate (p : ℕ) (t : State V) (s : Stack) (x y : ℕ)
    (h : pad (p*2) (val s) = blend p x y) :
    Stream.apply (device V) p t s =
      blend p ((V t.1).1.atCarry t.2.1 x y) ((V t.1).2.atCarry t.2.2 x y) := by
  induction p generalizing t s x y with
  | zero => rfl
  | succ p ih =>
    rw [show (p+1)*2 = p*2+1+1 by omega,pad,pad,blend,
      val_front,← val_tail, val_front,← val_tail,List.cons.injEq,List.cons.injEq] at h
    obtain ⟨hx,hy,hr⟩ := h
    simp only [Stream.apply,hx,hy,blend,Form.step_low,Form.step_high]
    exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
      (ih ((device V).next t (low x) (low y)) s.tail.tail (x/2) (y/2) hr))

variable [Finite Q]

def program := (machine (device V)).adapt (beginAt V) id

theorem compute (p : ℕ) (q : Q) (i k s w : Stack) (x y : ℕ)
    (h : pad (p*2) (val s) = blend p x y) :
    (program V).Runs q (deck i (clock p) s k [] [] w) q
      (deck i [] (s.drop (p*2)) k [] []
        ((blend p ((V q).1.eval x y) ((V q).2.eval x y)).reverse ++ w)) (6*p+1) := by
  have he := (Stream.run (device V) p i k (beginAt V q) s w).adapt (beginAt V) id q rfl
  rw [evaluate _ _ _ _ _ _ h] at he
  exact he

end Affine

end LinearQFT.BitCode
