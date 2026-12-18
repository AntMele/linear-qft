import LinearQFT.Tables.Ordered

/-! A single insertion into a table, including duplicate suppression. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd

def lengthAt (lens : Bank) : Val := .load lens 0 (.reg .pivot)

def fresh (values lens : Bank) : Val :=
  .select (lengthAt lens) (.reg .msg - .load values (.reg .pivot) (lengthAt lens - 1)) 1

def addLast (values lens : Bank) : Code :=
  .put values (.reg .pivot) (lengthAt lens) (.reg .msg) ▷
  .put lens 0 (.reg .pivot) (lengthAt lens + 1)

def push (values lens : Bank) : Code :=
  .branch (fresh values lens) (addLast values lens) .idle

variable {m n h p d D : ℕ} {a b : Mem} {l : Env} {values lens : Bank}
  {S : Fin n → Mask m} {i : Fin m} {j : Fin n}

structure Stored (a : Mem) (values lens : Bank) (S : Fin n → Mask m) : Prop where
  entries : ∀ j : Fin n, HasSet (a values j) (S j)
  length : ∀ j : Fin n, a lens 0 j = (S j).card

def Other (values lens : Bank) (a b : Mem) : Prop :=
  ∀ k, k ≠ values → k ≠ lens → b k = a k

theorem Other.refl (values lens : Bank) (a : Mem) : Other values lens a a := fun _ _ _ => rfl

theorem Other.trans {c : Mem} (x : Other values lens a b) (y : Other values lens b c) :
    Other values lens a c := fun _ h g => (y _ h g).trans (x _ h g)

def receive (S : Fin n → Mask m) (i : Fin m) (j : Fin n) : Fin n → Mask m :=
  Function.update S j (insert i (S j))

theorem lengthAt_spec (hs : Stored a values lens S) (hn : n ≤ max m h)
    (hj : l .pivot = j) :
    (lengthAt lens).eval (shape m h p d D) a l = (S j).card := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans hn)
  have hc : (S j).card ≤ m := by simpa using card_le_univ (S j)
  have hm : (S j).card ≤ limit m h p d D := small _ (hc.trans (le_max_left _ _))
  simp only [lengthAt,eval,cap_eq,Nat.zero_min,hj,min_eq_left hh,hs.length,min_eq_left hm]

theorem fresh_spec (hs : Stored a values lens S) (hn : n ≤ max m h) (hj : l .pivot = j)
    (hi : l .msg = i) (ha : ∀ z ∈ S j, z ≤ i) :
    (fresh values lens).eval (shape m h p d D) a l = 0 ↔ i ∈ S j := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans hn)
  have hm : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
  have hw : 1 ≤ limit m h p d D := by unfold limit; omega
  rw [fresh,eval, lengthAt_spec hs hn hj]
  split
  · next he =>
    have hz := card_eq_zero.mp he
    simp only [eval,cap_eq,min_eq_left hw,hz,notMem_empty,one_ne_zero]
  · next he =>
    have hu := Nat.pos_of_ne_zero he
    have hlast : a values j ((S j).card-1) ≤ i.val := by
      let k : Fin (S j).card := ⟨(S j).card-1, by omega⟩
      change a values j k ≤ i.val
      rw [hs.entries j k]
      exact ha _ (orderEmbOfFin_mem _ _ _)
    rw [eval_sub,eval.eq_5,eval_sub,lengthAt_spec hs hn hj]
    simp only [eval,cap_eq,hi,hj,min_eq_left hh,min_eq_left hm,min_eq_left hw,
      min_eq_left (hlast.trans hm)]
    rw [← stored_last (hs.entries j) ha hu]
    omega

theorem addLast_spec (hs : Stored a values lens S) (hn : n ≤ max m h)
    (hne : values ≠ lens) (hj : l .pivot = j) (hi : l .msg = i)
    (ha : ∀ z ∈ S j, z ≤ i) (hz : i ∉ S j) :
    let b := (addLast values lens).exec (shape m h p d D) l a
    Other values lens a b ∧ Stored b values lens (receive S i j) := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans hn)
  have hm : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
  have hw : 1 ≤ limit m h p d D := by unfold limit; omega
  have hc : (S j).card + 1 ≤ m := by
    simpa [card_insert_of_notMem hz] using card_le_univ (insert i (S j))
  have hc' : (S j).card + 1 ≤ limit m h p d D := small _ (hc.trans (le_max_left _ _))
  have hl : (S j).card ≤ limit m h p d D := by omega
  simp only [addLast,exec,eval,hi,hj,lengthAt,cap_eq,Nat.zero_min,min_eq_left hh,
    min_eq_left hm,min_eq_left hw,write_other (b := values) (b' := lens) _ _ _ hne.symm,
    hs.length j,min_eq_left hl,min_eq_left hc']
  refine ⟨fun k x y => ?_,?_,?_⟩
  · simp [write,x,y]
  · intro k
    by_cases he : k = j
    · subst k
      simp only [write_other _ _ _ hne,write_here,receive,Function.update_self]
      exact stored_append (hs.entries j) ha hz
    · have hk := Fin.val_injective.ne he
      simp only [write_other _ _ _ hne,write_row _ _ _ hk,receive,Function.update_of_ne he]
      exact hs.entries k
  · intro k
    by_cases he : k = j
    · subst k; simp [write,receive,card_insert_of_notMem hz]
    · have hk := Fin.val_injective.ne he
      simp [write,receive,hk,he,hne.symm,hs.length]

theorem push_specification (hs : Stored a values lens S) (hn : n ≤ max m h)
    (hne : values ≠ lens) (hj : l .pivot = j) (hi : l .msg = i)
    (ha : ∀ z ∈ S j, z ≤ i) :
    let b := (push values lens).exec (shape m h p d D) l a
    Other values lens a b ∧ Stored b values lens (receive S i j) := by
  simp only [push,exec,fresh_spec hs hn hj hi ha]
  split
  · next hz =>
    rw [receive,insert_eq_of_mem hz,Function.update_eq_self]
    exact ⟨Other.refl _ _ _,hs⟩
  · next hz => exact addLast_spec hs hn hne hj hi ha hz

end LinearQFT.DecodeRAM
