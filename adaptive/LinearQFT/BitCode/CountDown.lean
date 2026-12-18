import LinearQFT.BitCode.Decrement
import LinearQFT.BitCode.Fields

/-! Each positive decrement doubles both powers of two twice, and a final empty read terminates the loop. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Counter
open Block

inductive Tag | start (ok : Bool) | left | right | last
deriving Fintype

def emit : Block Bool (Unit ⊕ Unit) where
  State := Tag
  enter := Tag.start
  code
    | .start false => .read .workB (fun _ => .inr (.inr ()))
    | .start true => .push .first false (.inl .left)
    | .left => .push .first false (.inl .right)
    | .right => .push .second false (.inl .last)
    | .last => .push .second false (.inr (.inl ()))

theorem add (i h x k a b : Stack) :
    emit.Runs true (deck i h x k a b []) (.inl ())
      (deck i h x k (false::false::a) (false::false::b) []) 4 := by
  refine Path.step (y := .inl Tag.left) (u := deck i h x k (false::a) b []) ?_
    (Path.step (y := .inl Tag.right) (u := deck i h x k (false::false::a) b []) ?_
      (Path.step (y := .inl Tag.last) (u := deck i h x k (false::false::a) (false::b) []) ?_
        (Path.step ?_ (.nil _ _))))
  all_goals simp [emit,Action.run]

def countDown := (dec.seq emit).loop

theorem count_down (h x k : Stack) (p : ℕ) (i a b : Stack) (hi : val i = p) :
    ∃ j w, countDown.Runs () (deck i h x k a b []) ()
      (deck j h x k (zeros (p*2)++a) (zeros (p*2)++b) w)
        ((p+1)*(4*i.length+7)) := by
  induction p generalizing i a b with
  | zero =>
    obtain ⟨j,ht,_⟩ := seek h x k a b i 0
    simp only [hi,lt_self_iff_false,decide_false,↓reduceIte,Nat.add_zero,
      Nat.mul_zero] at ht
    have hu : dec.Runs () (deck i h x k a b []) false
        (deck j h x k a b (zeros i.length)) (4*i.length+3) := ht
    have hr : emit.Runs false (deck j h x k a b (zeros i.length)) (.inr ())
        (deck j h x k a b (zeros i.length)) 1 := .step rfl (.nil _ _)
    exact ⟨_,_,(hu.seq hr).done.mono (by omega)⟩
  | succ p ih =>
    obtain ⟨j,ht,hv⟩ := seek h x k a b i 0
    have hp : 0 < val i := hi.symm ▸ Nat.succ_pos _
    obtain ⟨hl,he⟩ := hv hp
    simp only [Nat.add_zero,pow_zero,mul_one,hi] at hl he
    simp only [decide_eq_true hp,if_pos hp,Nat.mul_zero,Nat.add_zero] at ht
    have hu : dec.Runs () (deck i h x k a b []) true
        (deck j h x k a b []) (4*i.length+3) := ht
    obtain ⟨l,w,hh⟩ := ih j (false::false::a) (false::false::b) (by omega)
    rw [hl] at hh
    refine ⟨l,w,?_⟩
    rw [Nat.succ_mul,zeros_add,List.append_assoc,List.append_assoc]
    exact ((hu.seq (add _ _ _ _ _ _)).again hh).mono (by apply le_of_eq; ring)

end Counter

end LinearQFT.BitCode
