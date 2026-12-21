import UnitaryQFT.Listing.Wires

/-! Embeddings for the low and high blocks. The data are stored on
consecutive wires and every call uses the same work register. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {a b w : ℕ}

def low (a b w : ℕ) : Fin (b+w) ↪ Fin (a+b+w) :=
  skip b a (by omega)

def high (a b w : ℕ) : Fin (a+w) ↪ Fin (a+b+w) :=
  skip 0 b (by omega)

theorem low_read (x : Word a) (y : Word b) (w : ℕ) :
    insert b (by omega : a+b+w = b+w+a) x (line w y) = line w (joinWord x y) := by
  funext i
  by_cases h : i.val < b
  · have hh : i.val < b+w := by omega
    simp [insert,h,hh,line,show i.val < a+b by omega,bit_low x y h]
  · have he := bit_high_join x y (le_of_not_gt h)
    by_cases h' : i.val < a+b
    · simp [insert,h,line,h',show i.val < b+a by omega,he]
    · simp [insert,h,line,h',show ¬i.val < b+a by omega,show ¬i.val-a < b by omega]

theorem high_read (x : Word a) (y : Word b) (w : ℕ) :
    insert 0 (by omega : a+b+w = a+w+b) y (line w x) = line w (joinWord x y) := by
  funext i
  by_cases h : i.val < b
  · simp [insert,h,line,show i.val < a+b by omega,bit_low x y h]
  · have he := bit_high_join x y (le_of_not_gt h)
    simp [insert,h,line,he,show (i.val-b < a) = (i.val < a+b) by apply propext; omega]

variable {gs : List (Gate (b+w))} {U : Sq (Word b)} {d : ℝ} {x y : Word b → Word b}

theorem Acts.low (a : ℕ) (h : Acts gs (line w ∘ x) (line w ∘ y) U d) (hd : 0 ≤ d)
    (t : Word a → Word a) (ht : Function.Injective t) :
    Acts (gs.map (Gate.relocate (Listing.low a b w)))
      (fun z : Word a × Word b => line w (joinWord (t z.1) (x z.2)))
      (fun z => line w (joinWord (t z.1) (y z.2))) (onRight (Word a) U) d := by
  have hf := inserted (o:=b) (by omega : a+b+w = b+w+a) (by omega)
  have he : Frame (Listing.low a b w) (fun u => insert b (by omega : a+b+w = b+w+a) (t u)) := by
    refine ⟨fun u => hf.onWires (t u),?_⟩
    rintro ⟨c,i⟩ ⟨c',i'⟩ hh
    have := hf.distinct (a₁:=(t c,i)) (a₂:=(t c',i')) hh
    obtain ⟨hl,hr⟩ := Prod.mk.inj this
    exact Prod.ext (ht hl) hr
  simpa only [Function.comp_apply,low_read] using (h.right hd he)

theorem Acts.high (a : ℕ) (h : Acts gs (line w ∘ x) (line w ∘ y) U d) (hd : 0 ≤ d) :
    Acts (gs.map (Gate.relocate (Listing.high b a w)))
      (fun z : Word b × Word a => line w (joinWord (x z.1) z.2))
      (fun z => line w (joinWord (y z.1) z.2)) (onLeft U (Word a)) d := by
  have hf := inserted (o:=0) (by omega : b+a+w = b+w+a) (by omega)
  simpa only [Function.comp_apply,high_read,Listing.high] using (h.left hd hf)

end UnitaryQFT.Preprocessing.Listing
