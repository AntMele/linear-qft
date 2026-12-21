import UnitaryQFT.Listing.Leaf

/-! The inverse on the overlapping block cancels the last transform
of the pair. The two reversals on this block cancel as well. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {b w r : ℕ} {d : ℝ} {gs : List (Gate (2*b+w))}

def pairProgram (b : ℕ) {w : ℕ} (gs : List (Gate (2*b+w))) :=
  leaf (b+b) (by omega : b+b ≤ 2*b) gs ++
    (Binary.backwards (leaf b (by omega : b ≤ 2*b) gs)).map
      (Gate.relocate (low b b (2*b+w)))

theorem pair_size (b : ℕ) (gs : List (Gate (2*b+w))) :
    (pairProgram b gs).length ≤ 8*(gs.length+9*(2*b)) := by
  have ha := leaf_size (b+b) (by omega : b+b ≤ 2*b) gs
  have hb := leaf_size b (by omega : b ≤ 2*b) gs
  have hc := Binary.backwards_size (leaf b (by omega : b ≤ 2*b) gs)
  rw [pairProgram,List.length_append,List.length_map]
  omega

theorem pair_iso (b : ℕ) : IsIso (pairQFT b) := (qft_iso _).coords _ _

theorem pair_correct (h : Acts gs (line w) (line w) (qft (2*b)) d) (hd : 0 ≤ d) :
    Acts (pairProgram b gs)
      (fun z : Word b × Word b => line (2*b+w) (joinWord z.1 z.2))
      (fun z => line (2*b+w) (joinWord (reflected z.1) z.2))
      (onRight (Word b) (qft b)ᴴ * pairQFT b) (d+d) := by
  have hp := (leaf_correct (b+b) (by omega : b+b ≤ 2*b) h).reindex
      (packOut b b) (joinEquiv b b)
  have hc := (leaf_correct b (by omega : b ≤ 2*b) h).inverse (qft_iso _)
  have hi := Acts.low (x:=reflected) (y:=id) b hc hd reflected
    (Function.Involutive.injective reflect_twice)
  have he : (line (2*b+w) ∘ reflected) ∘ (packOut b b) =
      fun z => line (2*b+w) (joinWord (reflected z.1) (reflected z.2)) := by
    funext ⟨i,j⟩; simp [reflected_out]
  rw [he] at hp
  exact hp.thenDo hi (pair_iso b)

def prefixPosition (b r u : ℕ) : Fin (b+b+u) ↪ Fin (b+(b+r)+u) :=
  skip 0 r (by omega)

theorem prefix_line (u : ℕ) (x y : Word b) (z : Word r) :
    insert 0 (by omega : b+(b+r)+u = b+b+u+r) z (line u (joinWord x y)) =
    line u (joinWord x (joinWord y z)) := by
  funext i
  by_cases h : i.val < r
  · simp [insert,h,line,show i.val < b+(b+r) by omega,
      bit_low _ _ (by omega : i.val < b+r),bit_low _ _ h]
  · have hh : r ≤ i.val := by omega
    have hc : i.val-r < b+b ↔ i.val < b+(b+r) := by omega
    simp [insert,line,h,hc]
    by_cases h' : i.val < b+r
    · simp [bit_low _ _ (by omega : i.val-r < b),bit_low _ _ h',bit_high_join _ _ hh]
    · simp [bit_high_join _ _ (by omega : b ≤ i.val-r),
        bit_high_join _ _ (by omega : b+r ≤ i.val),show i.val-r-b = i.val-(b+r) by omega]

def beginStep (b r : ℕ) {w : ℕ} (gs : List (Gate (2*b+w))) :=
  (pairProgram b gs).map (Gate.relocate (prefixPosition b r (2*b+w)))

noncomputable def lead (b r : ℕ) :=
  diagonal (Function.uncurry (@retained b (b+r) b)) * onLeft (qft b) (Word (b+r))

theorem begin_correct (h : Acts gs (line w) (line w) (qft (2*b)) d) (hd : 0 ≤ d) (r : ℕ) :
    Acts (beginStep b r gs)
      (fun z : Word b × Word (b+r) => line (2*b+w) (joinWord z.1 z.2))
      (fun z => line (2*b+w) (joinWord (reflected z.1) z.2)) (lead b r) (d+d) := by
  have hf := inserted (o:=0)
    (by omega : b+(b+r)+(2*b+w) = b+b+(2*b+w)+r) (by omega)
  have hh := ((pair_correct h hd).left (by positivity) hf).reindex
    (groupPair b r) (groupPair b r)
  rw [first_pair] at hh
  convert hh using 1 <;> funext ⟨x,v⟩ <;>
    obtain ⟨⟨y,z⟩,rfl⟩ := (joinEquiv b r).surjective v <;>
    simp [groupPair,prefix_line,-join_apply] <;> rfl

end UnitaryQFT.Preprocessing.Listing
