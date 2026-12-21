import UnitaryQFT.Decoder.Cancel
import UnitaryQFT.Decoder.Join
import UnitaryQFT.Decoder.Protected

/-! A collision of two witness paths would give a compatible closed
walk of positive degree at most t(t+1). The leading coefficient of
its product rules out precisely this event. -/
noncomputable section
namespace UnitaryQFT.Voting
open Finset Polynomial Decoder
set_option maxHeartbeats 1300000

variable {F I : Type} [Field F] [CharP F 2] [DecidableEq I] {α : Color → F}
    {Q : Partitions I} {m : Mate I} {t u : ℕ}

structure Move (α : Color → F) where
  level : ℕ
  color : Color
  other : ℕ → Color
  poly : (M4 F)[X]
  shape : Address α color other level poly
  nonzero : poly ≠ 0

def tag (b : Move α) := (b.color,b.other b.poly.natDegree)
def stepMatrix (b : Move α) := 1 + b.poly

/-- Each bucket move is right multiplication modulo X^(t(t+1)+1).
No assumption about distinct leaves appears here. -/
structure Coordinates (Q : Partitions I) (m : Mate I) (α : Color → F) (t : ℕ) where
  point : I → (M4 F)[X]
  constant : ∀ i, (point i).coeff 0 = 1
  coord : ∀ {u c i j}, u ≤ t → Q.Step u c i j →
    ∃ b : Move α, b.level = u ∧ tag b = (c,m u c i j) ∧
      X^(t*(t+1)+1) ∣ point i * stepMatrix b - point j

namespace Coordinates
variable (C : Coordinates Q m α t)

omit [CharP F 2] in
theorem walk {i j z : I} {c : Color} (hu : u+1 ≤ t)
    (hj : Q.Step (u+1) c i j) (hz : Q.Path m u j (Partitions.ban m (u+1) c i j) z) :
    ∃ (b : Move α) (bs : List (Move α)), tag b = (c,m (u+1) c i j) ∧
      (b::bs).IsChain (compatible tag) ∧
      2*((b::bs).map Move.level).sum ≤ (u+1)*(u+2) ∧
      X^(t*(t+1)+1) ∣ C.point i * ((b::bs).map stepMatrix).prod - C.point z := by
  induction u generalizing i j c with
  | zero =>
    obtain ⟨b,hb,hc,he⟩ := C.coord hu hj
    rw [Partitions.Path] at hz
    subst z
    refine ⟨b,[],hc,by simp,by simp [hb],?_⟩
    simpa using he
  | succ u ih =>
    obtain ⟨b,hb,hc,he⟩ := C.coord hu hj
    rw [Partitions.Path] at hz
    obtain ⟨d,hd,l,hl,hz⟩ := hz
    obtain ⟨a,bs,ha,hs,hw,hv⟩ := ih (by omega) hl hz
    refine ⟨b,a::bs,hc,?_,?_,?_⟩
    · apply List.isChain_cons_cons.mpr
      refine ⟨?_,hs⟩
      simp only [Partitions.ban,mem_insert,mem_singleton] at hd
      rw [compatible,hc,ha]
      exact ⟨fun h => hd (.inl h.symm),fun h => hd (.inr (congrArg Prod.snd h).symm)⟩
    · rw [List.map_cons,List.sum_cons,hb]
      nlinarith
    · rw [List.map_cons,List.prod_cons]
      exact path_cons _ _ _ _ _ he hv

include C in
theorem separated (h : Colors α) : Q.Separated m t := by
  intro u hu i c d l r hl hr hcd hn z hz hw
  obtain ⟨x,xs,hx,hs,hb,he⟩ := C.walk hu hl hz
  obtain ⟨y,ys,hy,hv,hf,hg⟩ := C.walk hu hr hw
  have hh : compatible tag x y := by rw [compatible,hx,hy]; exact ⟨hcd,hn⟩
  have hchain := chain_join tag hs hv hh
  have hd : (((x::xs).reverse ++ (y::ys)).map Move.level).sum ≤ t*(t+1) := by
    rw [List.map_append,List.map_reverse,List.sum_append,List.sum_reverse]
    have := Nat.mul_le_mul (show u+1 ≤ t by omega) (show u+2 ≤ t+1 by omega)
    omega
  have hc := cancel_start _ _ _ _ (C.constant i) he hg
  have ha := cancel_paths stepMatrix (fun b => b.shape.involution h) _ _ hc
  exact path_not_identity h Move.color Move.other Move.level Move.poly
    Move.shape Move.nonzero (by simp) hchain hd ha

end Coordinates
end UnitaryQFT.Voting
