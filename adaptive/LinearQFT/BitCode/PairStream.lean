import LinearQFT.BitCode.Weave

/-! A finite device reads two coordinate bits and writes two output bits per round. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Stream
open Block

structure Device (Q T : Type) where
  tag : T → Q
  next : T → Bool → Bool → T
  fst : T → Bool → Bool → Bool
  snd : T → Bool → Bool → Bool
  keep : ∀ t x y, tag (next t x y) = tag t

variable {Q T : Type} (D : Device Q T)

def apply : ℕ → T → Stack → Stack
  | 0,_,_ => []
  | k+1,t,s =>
    let x := front s
    let y := front s.tail
    D.fst t x y :: D.snd t x y :: apply k (D.next t x y) s.tail.tail

inductive PC
  | test | skip | left | right (x : Bool) | send (x y : Bool) | last (y : Bool)
deriving Fintype

def code : T × PC → Action ((T × PC) ⊕ Q)
  | (t,.test) => .read .size fun
    | some false => .inl (t,.skip)
    | _ => .inr (D.tag t)
  | (t,.skip) => .read .size fun _ => .inl (t,.left)
  | (t,.left) => .read .vertex fun x => .inl (t,.right (x.getD false))
  | (t,.right x) => .read .vertex fun y => .inl (t,.send x (y.getD false))
  | (t,.send x y) => .push .workA (D.fst t x y) (.inl (D.next t x y,.last (D.snd t x y)))
  | (t,.last y) => .push .workA y (.inl (t,.test))

variable [Finite T]

def machine : Block T Q where
  State := T × PC
  enter t := (t,.test)
  code := code D

def clock (p : ℕ) := zeros (p*2) ++ [true]

theorem clock_succ (p : ℕ) : clock (p+1) = false :: false :: clock p := by
  simp only [clock,show (p+1)*2 = p*2+1+1 by omega,zeros_succ,List.cons_append]

theorem pair (t : T) (p : ℕ) (i s k w : Stack) :
    let x := front s
    let y := front s.tail
    (machine D).Path (.inl (t,PC.test)) (deck i (clock (p+1)) s k [] [] w)
      (.inl (D.next t x y,PC.test))
      (deck i (clock p) s.tail.tail k [] [] (D.snd t x y :: D.fst t x y :: w)) 6 := by
  intro x y
  rw [clock_succ]
  refine Path.step (y := .inl (t,PC.skip)) (u := deck i (false::clock p) s k [] [] w) ?_
    (Path.step (y := .inl (t,PC.left)) (u := deck i (clock p) s k [] [] w) ?_
      (Path.step (y := .inl (t,PC.right x)) (u := deck i (clock p) s.tail k [] [] w) ?_
        (Path.step (y := .inl (t,PC.send x y)) (u := deck i (clock p) s.tail.tail k [] [] w) ?_
          (Path.step (y := .inl (D.next t x y,PC.last (D.snd t x y)))
            (u := deck i (clock p) s.tail.tail k [] [] (D.fst t x y :: w)) ?_
            (Path.step ?_ (.nil _ _))))))
  · simp [machine,code,Action.run]
  · simp [machine,code,Action.run]
  · cases s <;> simp [machine,code,Action.run,x,front]
  · unfold y; cases s.tail <;> simp [machine,code,Action.run,front]
  · simp [machine,code,Action.run]
  · simp [machine,code,Action.run]

theorem run (p : ℕ) (i k : Stack) (t : T) (s w : Stack) :
    (machine D).Runs t (deck i (clock p) s k [] [] w)
      (D.tag t) (deck i [] (s.drop (p*2)) k [] [] ((apply D p t s).reverse ++ w)) (6*p+1) := by
  induction p generalizing t s w with
  | zero =>
    simp only [apply,List.reverse_nil,List.nil_append,zero_mul,mul_zero,
      List.drop_zero,zero_add]
    refine Path.step ?_ (.nil _ _)
    simp [machine,code,Action.run,clock,zeros]
  | succ p ih =>
    let x := front s
    let y := front s.tail
    have h := ih (D.next t x y) s.tail.tail (D.snd t x y::D.fst t x y::w)
    rw [D.keep] at h
    have e : s.tail.tail.drop (p*2) = s.drop ((p+1)*2) := by
      rw [← List.drop_one,← List.drop_one,List.drop_drop,List.drop_drop]
      congr 1; omega
    rw [e] at h
    rw [show 6*(p+1)+1 = 6+(6*p+1) by omega]
    simp only [apply,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact (pair D t p i s k w).trans h

end Stream

end LinearQFT.BitCode
