import LinearQFT.Hardware.Alphabet

/-! Assign an address to every elementary coherent operation, including the resets used for clean scratch. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

theorem to_single (x : Frame Bool) : x = one (x ()) := by
  funext i; cases i; rfl

theorem emit {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {U : Sq A} {g : ℕ} (h : Discrete U g) {S : Set Wire} (hs : S.Finite)
    (hg : g ≤ S.ncard) (x : Frame A) : ∃ t, Emit S x U t ∧ Cost t g := by
  induction h generalizing S with
  | skip => exact ⟨_,.skip,.nil⟩
  | had =>
    rw [to_single x]
    exact ⟨_,.H,.single trivial⟩
  | piOverFour =>
    rw [to_single x]
    exact ⟨_,.phase (1 : Word 3),.single ⟨rfl,by decide⟩⟩
  | cnot =>
    obtain ⟨i,j,rfl⟩ := parts x
    rw [to_single i,to_single j]
    exact ⟨_,.cnot,.single trivial⟩
  | mul _ _ ih ih' =>
    obtain ⟨t,ht,ct⟩ := ih hs (by omega) x
    obtain ⟨s,hs,cs⟩ := ih' hs (by omega) x
    exact ⟨_,hs.seq ht,(cs.append ct).mono (by omega)⟩
  | left _ _ ih =>
    obtain ⟨i,j,rfl⟩ := parts x
    obtain ⟨t,ht,ct⟩ := ih hs hg i
    exact ⟨_,ht.left j,ct⟩
  | view _ hv ih =>
    obtain ⟨y,hy⟩ := translate hv x
    obtain ⟨t,ht,ct⟩ := ih hs hg y
    exact ⟨_,ht.view hy,ct⟩
  | @clean A B _ _ _ _ _ _ U V g _ hr ih =>
    obtain ⟨y,hy⟩ := allocate B hs (by omega)
    have := enough hs hy
    obtain ⟨t,ht,ct⟩ := ih (S := S \ Set.range y) hs.diff (by omega) (pair x y)
    exact ⟨_,.clean hy (lists B) ht hr,((Cost.clears y).append ct).mono (by omega)⟩
  | mono _ _ ih =>
    obtain ⟨t,ht,ct⟩ := ih hs (by omega) x
    exact ⟨t,ht,ct.mono (by omega)⟩

end LinearQFT.Hardware
