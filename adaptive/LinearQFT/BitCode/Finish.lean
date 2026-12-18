import LinearQFT.BitCode.Canonical

/-! Remove high zero bits, keep a single bit for zero and return the canonical pair of answers. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Finish
open Block

inductive PC | seek | copy | push (b : Bool) | zero | second
deriving Fintype

def code : PC → Action (PC ⊕ Unit)
  | .seek => .read .workA fun
    | none => .inl .zero
    | some false => .inl .seek
    | some true => .inl (.push true)
  | .copy => .read .workA fun
    | none => .inl .second
    | some b => .inl (.push b)
  | .push b => .push .first b (.inl .copy)
  | .zero => .push .first false (.inl .second)
  | .second => .push .second false (.inr ())

def program (Q : Type) : Block Q Unit where
  State := PC
  enter _ := .seek
  code := code

variable (Q : Type) (i s k : Stack)

theorem copy (w u : Stack) :
    (program Q).Path (.inl PC.copy) (deck i [] s k u [] w) (.inr ())
      (deck i [] s k (w.reverse ++ u) [false] []) (2*w.length+2) := by
  induction w generalizing u with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,mul_zero,zero_add]
    refine Path.step (y := .inl PC.second) (u := deck i [] s k u [] []) ?_
      (Path.step ?_ (.nil _ _))
    · rfl
    · simp [program,code,Action.run]
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(w.length+1)+2=1+(1+(2*w.length+2)) by omega]
    refine Path.step (y := .inl (PC.push b)) (u := deck i [] s k u [] w) ?_
      (Path.step ?_ (ih (b::u)))
    · simp [program,code,Action.run]
    · simp [program,code,Action.run]

theorem seek (q : Q) (w : Stack) :
    (program Q).Runs q (deck i [] s k [] [] w) ()
      (deck i [] s k (encode (val w.reverse)) [false] []) (2*w.length+3) := by
  induction w with
  | nil =>
    simp only [List.reverse_nil,val,encode_zero,List.length_nil,mul_zero,zero_add]
    refine Path.step (y := .inl PC.zero) (u := deck i [] s k [] [] []) ?_
      (Path.step (y := .inl PC.second) (u := deck i [] s k [false] [] []) ?_
        (Path.step ?_ (.nil _ _)))
    · rfl
    · simp [program,code,Action.run]
    · simp [program,code,Action.run]
  | cons b w ih =>
    rw [List.reverse_cons,List.length_cons]
    cases b with
    | false =>
      rw [show val (w.reverse ++ [false]) = val w.reverse by simp [val_append,val]]
      refine (Path.step (x := PC.seek) ?_ ih).mono ?_
      · simp [program,code,Action.run]
      · omega
    | true =>
      rw [top_one]
      refine (Path.step (x := PC.seek) (y := .inl (PC.push true)) (u := deck i [] s k [] [] w)
        ?_ (Path.step ?_ (copy Q i s k w [true]))).mono ?_
      · simp [program,code,Action.run]
      · simp [program,code,Action.run]
      · omega

theorem done (q : Q) {w : Stack} {x : ℕ} (h : val w = x) :
    (program Q).Runs q (deck i [] s k [] [] w.reverse) ()
      (deck i [] s k (encode x) (encode 0) []) (2*w.length+3) := by
  simpa only [List.reverse_reverse,List.length_reverse,h,encode_zero] using seek Q i s k q w.reverse

end Finish

end LinearQFT.BitCode
