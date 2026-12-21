import UnitaryQFT.Decoder.Pairing
import UnitaryQFT.Decoder.VoteTrees

/-! Reversing one descending path and continuing along its sibling
keeps consecutive leading pairs compatible, including at the junction. -/

namespace UnitaryQFT.Voting

theorem chain_join {B : Type} (e : B → Color × Color) {x y : B} {xs ys : List B}
    (hx : (x::xs).IsChain (Decoder.compatible e))
    (hy : (y::ys).IsChain (Decoder.compatible e)) (h : Decoder.compatible e x y) :
    ((x::xs).reverse ++ (y::ys)).IsChain (Decoder.compatible e) := by
  refine List.IsChain.append (List.isChain_reverse.mpr (hx.imp ?_)) hy ?_
  · intro a b hab
    refine ⟨hab.1.symm, fun he => hab.2 ?_⟩
    rw [he,Prod.swap_swap]
  · simpa only [List.getLast?_reverse,List.head?_cons,Option.mem_some_iff,
      forall_eq'] using h

end UnitaryQFT.Voting
