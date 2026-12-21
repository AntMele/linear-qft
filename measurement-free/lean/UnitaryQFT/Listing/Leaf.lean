import UnitaryQFT.Listing.Pad

/-! A leaf of the overlapping layout. The same P padding wires
and w work wires are available at every call. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {s t w P : ℕ} {d : ℝ}

def position (s P w : ℕ) (hs : s ≤ P) : Fin (P+w) ↪ Fin (s+(P+w)) :=
  ((Translate.Window.input 0 s (n:=s) (by omega) hs).place w).trans
    (Equiv.cast (congrArg Fin (Nat.add_assoc s P w))).toEmbedding

theorem position_val (s P w : ℕ) (hs : s ≤ P) (i : Fin (P+w)) :
    (position s P w hs i).val = (if P-s ≤ i.val ∧ i.val < P then i.val-(P-s) else s+i.val) := by
  let v := Translate.Window.input 0 s (n:=s) (by omega) hs
  have cast_val {a b : ℕ} (h : a = b) (i : Fin a) :
      (Equiv.cast (congrArg Fin h) i).val = i.val := by subst b; rfl
  change (Equiv.cast (congrArg Fin (Nat.add_assoc s P w)) (v.place w i)).val = _
  rw [cast_val (Nat.add_assoc s P w)]
  change v.wire i.val = _
  simp [v,Translate.Window.wire,Translate.Window.input,Nat.sub_add_cancel hs]

theorem replace_line (s t w : ℕ) (x : Word s) :
    Schedule.replace (position s (s+t) w (by omega)) (fun _ => false)
      (line w (zerosBelow t x)) = line (s+t+w) x := by
  let e := position s (s+t) w (by omega)
  funext j
  by_cases hh : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hh
    rw [(Schedule.on_wires e _).read,line,line]
    dsimp only [e]
    rw [position_val,Nat.add_sub_cancel_left]
    by_cases h : i.val < t
    · simp [show ¬t ≤ i.val by omega,zerosBelow,bit_low _ _ h]
    · have h' : t ≤ i.val := by omega
      by_cases hi : i.val < s+t
      · simp [hi,h',show i.val-t < s by omega,zerosBelow,bit_high_join _ _ h']
      · simp [hi]
  · have hj : ¬ j.val < s := by
      intro h
      apply hh
      refine ⟨⟨t+j.val,by omega⟩,Fin.ext ?_⟩
      simp only [e,position_val,Nat.add_sub_cancel_left]
      split <;> omega
    rw [line,if_neg hj,Schedule.replace,dif_neg hh]

def subcall (s t w : ℕ) (gs : List (Gate (s+t+w))) :=
  (padded s t w gs).map (Gate.relocate (position s (s+t) w (by omega)))

def resize (s t : ℕ) {P w : ℕ} (h : s+t=P) (gs : List (Gate (P+w))) :
    List (Gate (s+(P+w))) := h ▸ subcall s t w (h.symm ▸ gs)

def leaf (s : ℕ) {P w : ℕ} (hs : s ≤ P) (gs : List (Gate (P+w))) :
    List (Gate (s+(P+w))) :=
  resize s (P-s) (Nat.add_sub_of_le hs) gs

theorem leaf_eq (s t w : ℕ) (gs : List (Gate (s+t+w))) :
    leaf s (by omega : s ≤ s+t) gs = subcall s t w gs := by
  unfold leaf
  have step (u : ℕ) (h : s+u=s+t) : resize s u h gs = subcall s t w gs := by
    have he := Nat.add_left_cancel h
    subst u
    rfl
  exact step _ _

theorem leaf_size (s : ℕ) (hs : s ≤ P) (gs : List (Gate (P+w))) :
    (leaf s hs gs).length ≤ gs.length+9*P := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [leaf_eq,subcall,List.length_map]
  exact padded_length _ _ _ _

theorem leaf_correct (s : ℕ) (hs : s ≤ P) {gs : List (Gate (P+w))}
    (h : Acts gs (line w) (line w) (qft P) d) :
    Acts (leaf s hs gs) (line (P+w)) (line (P+w) ∘ reflected) (qft s) d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [leaf_eq]
  have hc := (padded_correct s t h).place
    (Schedule.on_wires (position s (s+t) w (by omega)) (fun _ => false))
  convert hc using 1 <;> funext x <;> exact (replace_line s t w _).symm

end UnitaryQFT.Preprocessing.Listing
