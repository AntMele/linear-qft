import LinearQFT.Control.Script

/-!
A fixed program must produce exactly the prescribed set of records on
each input. Both the program and the cost factor are independent of
the input width and the replies.
-/

namespace LinearQFT.Control
open Assembly

variable {X Y : Type} {s : Scope X} {t u : X → Traces} {g h n : X → ℕ}

def Drives (s : Scope X) (t : X → Traces) (g : X → ℕ) :=
  ∃ (k : Script) (c : ℕ), ∀ x, k.paths (s x) = t x ∧ k.steps (s x) ≤ c*(g x+1)

def repeatTraces (n : X → ℕ) (v : Steps n → Traces) (x : X) :=
  chain (n x) (fun i => v ⟨x,i⟩)

theorem Writes.drives {t : X → Tape} (a : Writes s t g) :
    Drives s (fun x => fixed (t x)) g := by
  obtain ⟨k,c,hc⟩ := a
  exact ⟨.basic k,c,fun x => ⟨congrArg fixed (hc x).1,(hc x).2⟩⟩

namespace Drives

theorem change (a : Drives s t g) (ht : ∀ x, t x = u x) : Drives s u g := funext ht ▸ a

theorem mono (a : Drives s t g) (hgh : ∀ x, g x ≤ h x) : Drives s t h := by
  obtain ⟨k,c,hc⟩ := a
  exact ⟨k,c,fun x => ⟨(hc x).1,(hc x).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (hgh x) _))⟩⟩

theorem scale (a : Drives s t g) (b : ℕ) (he : ∀ x, g x ≤ b*(h x+1)) : Drives s t h := by
  obtain ⟨k,c,hc⟩ := a
  refine ⟨k,c*(b+1),fun x => ⟨(hc x).1,(hc x).2.trans ?_⟩⟩
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (by have := he x; omega)

theorem pull (a : Drives s t g) (r : Y → X) :
    Drives (fun y => s (r y)) (fun y => t (r y)) (fun y => g (r y)) := by
  obtain ⟨k,c,hc⟩ := a
  exact ⟨k,c,fun _ => hc _⟩

theorem nil (s : Scope X) : Drives s (fun _ => fixed []) (fun _ => 0) :=
  (Writes.nil s).drives

theorem thenDo (a : Drives s t g) (b : Drives s u g) :
    Drives s (fun x => follow (t x) (u x)) g := by
  obtain ⟨k,c,hc⟩ := a
  obtain ⟨l,d,hd⟩ := b
  refine ⟨k.seq l,c+d+1,fun x => ⟨by rw [Script.paths,(hc x).1,(hd x).1],?_⟩⟩
  rw [Script.steps,add_mul,add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (hc x).2 (hd x).2) (by omega)

theorem seq (a : Drives s t g) (b : Drives s u h) :
    Drives s (fun x => follow (t x) (u x)) (fun x => g x + h x) :=
  (a.mono (fun _ => Nat.le_add_right _ _)).thenDo (b.mono (fun _ => Nat.le_add_left _ _))

theorem branch {c : X → Prop} [DecidablePred c] (hc : Known s (fun x => (decide (c x)).toNat))
    (ha : Drives (fun i : Subtype c => s i) (fun i => t i) (fun i => g i))
    (hb : Drives (fun i : {i // ¬ c i} => s i) (fun i => t i) (fun i => g i)) :
    Drives s t g := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,i,hi⟩ := ha
  obtain ⟨b,j,hj⟩ := hb
  refine ⟨.test v a b,i+j+v.weight+1,?_⟩
  intro x
  simp only [Script.paths,Script.steps,hv,add_mul,one_mul]
  by_cases h : c x
  · have hh := hi ⟨x,h⟩
    simp [h]
    exact ⟨hh.1,by nlinarith [hh.2]⟩
  · have hh := hj ⟨x,h⟩
    simp [h]
    exact ⟨hh.1,by nlinarith [hh.2]⟩

theorem each {v : Steps n → Traces} (hn : Known s n)
    (hv : Drives (loop s n) v (fun j => g j.1)) :
    Drives s (repeatTraces n v) (fun x => n x * (g x + 1)) := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨k,c,hc⟩ := hv
  refine ⟨.loop e k,c+2+e.weight+1,?_⟩
  intro x
  constructor
  · rw [Script.paths,he,repeatTraces]
    apply congrArg (chain (n x))
    funext j
    exact (hc ⟨x,j⟩).1
  · rw [Script.steps,he]
    have hh : (∑ i : Fin (n x), (k.steps ((s x).bind i) + 2)) ≤
        ∑ _i : Fin (n x), (c+2)*(g x+1) :=
      Finset.sum_le_sum (fun i _ => by
        have h1 : k.steps ((s x).bind i) ≤ c*(g x+1) := (hc ⟨x,i⟩).2
        rw [add_mul]; omega)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    rw [mul_left_comm] at hh
    dsimp only
    rw [mul_add _ _ 1, mul_one, add_mul, add_mul]
    omega


end Drives
end LinearQFT.Control
