import LinearQFT.Control.Pulses

/-!
The recursive adder is generated with two counted loops. The carry
for bit i+1 is stored at position i in the first word.
-/

namespace LinearQFT.Control
open Assembly

def previous (x : Span) (k : Wire) (i : ℕ) := if i = 0 then k else x.get (i-1)

def sweep (g : Wire → Wire → Wire → Tape) (p : ℕ) (d : Bool) (x y : Span) (k : Wire) :=
  (Kernel.indices p d).flatMap (fun i : Fin p => g (x.get i) (y.get i) (previous x k i))

theorem sweep_up (g : Wire → Wire → Wire → Tape) (p : ℕ) (x y : Span) (k : Wire) :
    sweep g (p+1) false x y k = g (x.get 0) (y.get 0) k ++
      sweep g p false (x.drop 1) (y.drop 1) (x.get 0) := by
  simp only [sweep, Kernel.indices, Bool.false_eq_true,if_false,List.finRange_succ,
    List.flatMap_cons,List.flatMap_map]
  apply congrArg (g (x.get 0) (y.get 0) k ++ ·)
  apply congrArg (fun f => (List.finRange p).flatMap f)
  funext i
  simp only [Fin.val_succ,Span.drop_get,previous]
  rw [if_neg (by omega : i.val+1 ≠ 0),Nat.add_sub_cancel,add_comm 1 i.val]
  split
  · next hi => rw [hi]
  · rw [Nat.add_sub_of_le (by omega)]

theorem sweep_down (g : Wire → Wire → Wire → Tape) (p : ℕ) (x y : Span) (k : Wire) :
    sweep g (p+1) true x y k =
      sweep g p true (x.drop 1) (y.drop 1) (x.get 0) ++ g (x.get 0) (y.get 0) k := by
  simp only [sweep,Kernel.indices,if_true,List.finRange_succ,List.reverse_cons,← List.map_reverse,
    List.flatMap_append,List.flatMap_map,List.flatMap_singleton]
  apply congrArg (· ++ g (x.get 0) (y.get 0) k)
  apply congrArg (fun f => (List.finRange p).reverse.flatMap f)
  funext i
  simp only [Fin.val_succ,Span.drop_get,previous]
  rw [if_neg (by omega : i.val+1 ≠ 0),Nat.add_sub_cancel,add_comm 1 i.val]
  split
  · next hi => rw [hi]
  · rw [Nat.add_sub_of_le (by omega)]

theorem two_sweeps (p : ℕ) (x y : Span) (k : Wire) :
    sweep majTape p false x y k ++ sweep umaTape p true x y k = ripple p x y k := by
  induction p generalizing x y k with
  | zero => rfl
  | succ p ih => rw [sweep_up,sweep_down,ripple,← List.append_assoc, List.append_assoc _ _ (sweep ..),
      ih]

namespace Writes

variable {X : Type} {s : Scope X} {p : X → ℕ} {x y : X → Span}

theorem rippleTape (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun i => ripple (p i) (x i) (y i) carry) p := by
  have hi := Known.index s p
  have a := (hx.inside p).get hi
  have b := (hy.inside p).get hi
  have c : Named (loop s p) (fun i => previous (x i.1) carry i.2.val) :=
    Named.choose (hi.eq (Known.lit _ 0)) (Named.fixed _ carry)
      ((hx.inside p).get (hi.sub (Known.lit _ 1)))
  have hh : ∀ i, 3 ≤ (loop s p i).width := fun i => hw i.1
  have hf := times hp false (maj a b c hh)
  have hr := times hp true (uma a b c hh)
  exact (hf.thenDo hr).change (fun i => two_sweeps (p i) (x i) (y i) carry)

theorem adder (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun i => Assembly.add (p i) (x i) (y i)) p :=
  ((reset (Named.fixed s carry)).mono (fun _ => Nat.zero_le _)).thenDo (rippleTape hx hy hp hw)

theorem subtract (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun i => Assembly.sub (p i) (x i) (y i)) p :=
  ((reset (Named.fixed s carry)).mono (fun _ => Nat.zero_le _)).thenDo (rippleTape hx hy hp hw).reverse

end Writes
end LinearQFT.Control
