import LinearQFT.BitCode.Canonical

/-! Binary decrement on the index tape. The scratch tape holds the length of the initial run of zeros. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Counter
open Block

inductive PC | seek | save | clear | restore | one
deriving Fintype

def code : PC → Action (PC ⊕ Bool)
  | .seek => .read .index fun
    | none => .inr false
    | some false => .inl .save
    | some true => .inl .clear
  | .save => .push .workA false (.inl .seek)
  | .clear => .push .index false (.inl .restore)
  | .restore => .read .workA fun
    | none => .inr true
    | some _ => .inl .one
  | .one => .push .index true (.inl .restore)

def dec : Block Unit Bool where
  State := PC
  enter _ := .seek
  code := code

variable (h x k a b : Stack)

theorem restore (i : Stack) (z : ℕ) :
    ∃ j, j.length = i.length+z ∧ val j + 1 = (val i+1)*2^z ∧
      dec.Path (.inl PC.restore) (deck i h x k a b (zeros z)) (.inr true)
        (deck j h x k a b []) (2*z+1) := by
  induction z generalizing i with
  | zero =>
    refine ⟨i,rfl,by simp,?_⟩
    exact .step rfl (.nil _ _)
  | succ z ih =>
    obtain ⟨j,hj,hv,ht⟩ := ih (true :: i)
    refine ⟨j,by simp at hj; omega,?_,?_⟩
    · rw [hv,val,pow_succ]
      simp only [Bool.toNat_true]
      ring
    rw [show 2*(z+1)+1 = 1+(1+(2*z+1)) by omega,zeros_succ]
    refine Path.step (y := .inl PC.one) (u := deck i h x k a b (zeros z)) ?_
      (Path.step (u := deck (true::i) h x k a b (zeros z)) ?_ ht)
    · simp [dec,code,Action.run]
    · simp [dec,code,Action.run]

theorem seek (i : Stack) (z : ℕ) :
    ∃ j, dec.Path (.inl PC.seek) (deck i h x k a b (zeros z))
        (.inr (decide (0 < val i))) (deck j h x k a b (if 0 < val i then [] else zeros (i.length+z))) (4*i.length+2*z+3) ∧
      (0 < val i → j.length = i.length+z ∧ val j + 1 = val i*2^z) := by
  induction i generalizing z with
  | nil =>
    refine ⟨[],?_,by simp [val]⟩
    simp only [val,lt_self_iff_false,decide_false]
    have hn : dec.Path (.inl PC.seek) (deck [] h x k a b (zeros z)) (.inr false)
        (deck [] h x k a b (zeros z)) 1 := .step rfl (.nil _ _)
    simpa [val] using hn.mono (by omega : 1 ≤ 4*([] : Stack).length+2*z+3)
  | cons u i ih =>
    cases u with
    | false =>
      obtain ⟨j,ht,hv⟩ := ih (z+1)
      refine ⟨j,?_,?_⟩
      · simp only [show val (false::i) = 2*val i by simp [val],
          show (0 < 2 * val i) = (0 < val i) by simp,List.length_cons,show i.length+1+z=i.length+(z+1) by omega]
        refine (Path.step (x := PC.seek) (y := .inl PC.save) (u := deck i h x k a b (zeros z))
          ?_ (Path.step (u := deck i h x k a b (zeros (z+1))) ?_ ht)).mono ?_
        · simp [dec,code,Action.run]
        · simp [dec,code,Action.run,zeros_succ]
        · omega
      · simp only [val,Bool.toNat_false,zero_add,List.length_cons]
        intro hi
        obtain ⟨hl,he⟩ := hv (by omega)
        rw [he,pow_succ]
        exact ⟨by omega,by ring⟩
    | true =>
      obtain ⟨j,hl,he,ht⟩ := restore h x k a b (false::i) z
      refine ⟨j,?_,?_⟩
      · have hi : 0 < val (true::i) := by simp [val]
        rw [decide_eq_true hi,if_pos hi]
        refine (Path.step (x := PC.seek) (y := .inl PC.clear) (u := deck i h x k a b (zeros z))
          ?_ (Path.step (u := deck (false::i) h x k a b (zeros z)) ?_ ht)).mono ?_
        · simp [dec,code,Action.run]
        · simp [dec,code,Action.run]
        · omega
      · intro _
        exact ⟨hl,by rw [he]; simp [val,add_comm]⟩

end Counter

end LinearQFT.BitCode
