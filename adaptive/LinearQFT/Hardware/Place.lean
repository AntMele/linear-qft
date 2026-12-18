import LinearQFT.Hardware.Space
import LinearQFT.Hardware.Close

/-! Compile each adaptive Clifford+T history to addressed elementary instructions with its own budget. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S T R : Set Wire} {x : Frame A} {y : Frame B} {z : Frame C} {w : Frame D}
  {F : Process A B} {g : F.Outcome → ℕ} {t : F.Outcome → Tape}

theorem places (h : Runtime F g) : Places F g := by
  induction h with
  | coherent h =>
    intro S hs hg x
    obtain ⟨t,ht,ct⟩ := emit h hs (hg ()) x
    exact ⟨_,_,_,.fixed (.coherent ht),fun _ => .same hs ct⟩
  | reset A B =>
    intro S hs hg x
    obtain ⟨y,hy⟩ := allocate B hs (hg ())
    exact ⟨_,_,_,.fixed (reset x hy),
      fun _ => ⟨hs.diff,(enough hs hy).symm.le,.clears y⟩⟩
  | read A B =>
    intro S hs _ z
    obtain ⟨x,y,rfl⟩ := parts z
    have hu := hs.union (Set.finite_range y)
    exact ⟨_,_,_,.fixed (read S x y),
      fun i => ⟨hu,(Set.ncard_le_ncard Set.subset_union_left hu).trans
        (Nat.le_add_right _ _),Cost.observes y i⟩⟩
  | sample A I =>
    intro S hs hg x
    have he : 3 * width I ≤ S.ncard := hg (zeros I)
    obtain ⟨y,hy⟩ := allocate I hs (by omega)
    exact ⟨_,_,_,.fixed (sample x hy),fun i => .same hs (sample_cost y i)⟩
  | bind _ k ih ih' => exact ih.bind ih' (fun i => (k i).tp)
  | left _ _ ih =>
    intro S hs hg x
    obtain ⟨x,w,rfl⟩ := parts x
    obtain ⟨T,y,t,he,hb⟩ := ih S hs hg x
    exact ⟨_,_,_,he.left w,hb⟩
  | view _ ho hi ih =>
    intro S hs hg x
    obtain ⟨u,hu⟩ := translate hi x
    obtain ⟨T,y,t,he,hb⟩ := ih S hs hg u
    choose w hw using fun i => translate ho.symm (y i)
    exact ⟨_,_,_,he.view hu (w := w) (fun i => (hw i).symm),hb⟩
  | @rename A B _ _ _ _ _ _ F G g _ e hk ih =>
    intro S hs hg x
    have hu : ∀ i, g i ≤ S.ncard := by
      intro i
      simpa only [e.apply_symm_apply] using hg (e.symm i)
    obtain ⟨T,y,t,he,hb⟩ := ih S hs hu x
    exact ⟨_,_,_,he.rename (G := G) e hk,fun i => hb (e i)⟩
  | mono _ h ih =>
    intro S hs hg x
    obtain ⟨T,y,t,he,hb⟩ := ih S hs (fun i => (h i).trans (hg i)) x
    exact ⟨_,_,_,he,fun i => (hb i).mono (h i)⟩

end LinearQFT.Hardware
