import UnitaryQFT.Listing.Layout

/-! Emit gates on their final physical wires in one pass. Each
overlapping pair is translated once, irrespective of how many
previous blocks have already been transformed. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n b w r q L u : ℕ} {d : ℝ} {gs : List (Gate (2*b+w))}

def suffix (u : ℕ) {q n : ℕ} (h : q ≤ n) : Fin (q+u) ↪ Fin (n+u) :=
  skip q (n-q) (by omega)

theorem suffix_val (u : ℕ) (h : q ≤ n) (i : Fin (q+u)) :
    (suffix u h i).val = (if i.val < q then i.val else i.val+(n-q)) := by
  simp only [suffix,skip,Function.Embedding.coeFn_mk]
  split <;> rfl

theorem suffix_step (h : b+q ≤ n) (i : Fin (q+u)) :
    suffix u h (low b q u i) = suffix u (by omega : q ≤ n) i := by
  apply Fin.ext
  rw [suffix_val,suffix_val]
  simp only [low,skip,Function.Embedding.coeFn_mk]
  split_ifs <;> dsimp only at * <;> omega

theorem translate_tail (h : b+q ≤ n) (l : List (Gate (q+u))) :
    (l.map (Gate.relocate (low b q u))).map (Gate.relocate (suffix u h)) =
    l.map (Gate.relocate (suffix u (by omega : q ≤ n))) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> simp only [Function.comp_apply,Gate.relocate,suffix_step]

/-- Every recursive call emits only the next pair and inverse.
The base case emits the final call, including padding. -/
def scan (gs : List (Gate (2*b+w))) (n : ℕ) :
    {q L : ℕ} → Layout b q L → q ≤ n → List (Gate (n+(2*b+w)))
  | q,_,.last _ _,h =>
      (leaf q (by omega : q ≤ 2*b) gs).map (Gate.relocate (suffix _ h))
  | _,_,.more (q:=q) _ (.last _ _),h =>
      (leaf (b+q) (by omega : b+q ≤ 2*b) gs).map (Gate.relocate (suffix _ h))
  | _,_,.more _ (.more (q:=r) hb t),h =>
      (beginStep b r gs).map (Gate.relocate (suffix _ h)) ++ scan gs n (.more hb t) (by omega)

theorem scan_step (gs : List (Gate (2*b+w))) (hb : 0 < b) (t : Layout b r L)
    (h : b+(b+r) ≤ n) :
    scan gs n (.more hb (.more hb t)) h =
      (beginStep b r gs).map (Gate.relocate (suffix _ h)) ++
        scan gs n (.more hb t) (by omega) := by
  cases t <;> rfl

theorem scan_spec (gs : List (Gate (2*b+w))) (s : Layout b q L) (h : q ≤ n) :
    scan gs n s h = (layout gs s).map (Gate.relocate (suffix _ h)) := by
  induction s with
  | last => rfl
  | more _ t ih =>
    cases t with
    | last => rfl
    | more =>
      rw [scan_step, many,List.map_append,translate_tail,ih]

theorem scan_full (gs : List (Gate (2*b+w))) (s : Layout b n L) :
    scan gs n s le_rfl = layout gs s := by
  rw [scan_spec]
  have hs : Gate.relocate (suffix (2*b+w) (le_rfl : n ≤ n)) = id := by
    have hh (i : Fin (n+(2*b+w))) : suffix (2*b+w) (le_rfl : n ≤ n) i = i := by
      apply Fin.ext
      simp [suffix_val]
    funext g
    cases g <;> simp [Gate.relocate,hh]
  rw [hs,List.map_id]

def emit (gs : List (Gate (2*b+w))) (s : Layout b n L) :=
  scan gs n s le_rfl ++ reversal n (2*b+w)

theorem emit_length (gs : List (Gate (2*b+w))) (s : Layout b n L) :
    (emit gs s).length ≤ calls L * (8*(gs.length+9*(2*b))) + 2*n := by
  rw [emit,scan_full,List.length_append,reversal_length]
  exact Nat.add_le_add (layout_size _ _) (by omega)

theorem emit_correct (s : Layout b n L) (hd : 0 ≤ d)
    (h : Acts gs (line w) (line w) (qft (2*b)) d) :
    Acts (emit gs s) (line (2*b+w)) (line (2*b+w)) (qft n) (calls L*d+truncError b L) := by
  have he : run (reversal n (2*b+w)) * move (line (2*b+w) ∘ reflected) =
      move (line (n:=n) (2*b+w)) := by
    rw [reverse_line]
    congr 1
    funext x
    simp [reflect_twice]
  rw [emit,scan_full]
  exact chain ((layout_correct h hd s).finish he) (post (line_iso _ _) s.error)

end UnitaryQFT.Preprocessing.Listing
