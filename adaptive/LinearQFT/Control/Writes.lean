import LinearQFT.Control.Kernel

/-!
A uniform O(g+1) word-operation certificate. The witnesses are a single
finite syntax tree and a natural number, both independent of the input.
-/

namespace LinearQFT.Control
open Assembly

variable {X Y : Type} {s : Scope X} {t u : X → Tape} {g h n : X → ℕ}

def Writes (s : Scope X) (t : X → Tape) (g : X → ℕ) :=
  ∃ (k : Kernel) (c : ℕ), ∀ x, k.eval (s x) = t x ∧ k.steps (s x) ≤ c*(g x+1)

abbrev Constant (s : Scope X) (t : X → Tape) := Writes s t (fun _ => 0)

def repeatTape (n : X → ℕ) (d : Bool) (v : Steps n → Tape) (x : X) :=
  (Kernel.indices (n x) d).flatMap (fun i : Fin (n x) => v ⟨x,i⟩)

namespace Writes

theorem change (a : Writes s t g) (ht : ∀ x, t x = u x) : Writes s u g := funext ht ▸ a

theorem mono (a : Writes s t g) (hgh : ∀ x, g x ≤ h x) : Writes s t h := by
  obtain ⟨k,c,hc⟩ := a
  exact ⟨k,c,fun x => ⟨(hc x).1,(hc x).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (hgh x) _))⟩⟩

theorem scale (a : Writes s t g) (b : ℕ) (he : ∀ x, g x ≤ b*(h x+1)) : Writes s t h := by
  obtain ⟨k,c,hc⟩ := a
  refine ⟨k,c*(b+1),fun x => ⟨(hc x).1,(hc x).2.trans ?_⟩⟩
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (by have := he x; omega)

theorem pull (a : Writes s t g) (r : Y → X) :
    Writes (fun y => s (r y)) (fun y => t (r y)) (fun y => g (r y)) := by
  obtain ⟨k,c,hc⟩ := a
  exact ⟨k,c,fun _ => hc _⟩

theorem nil (s : Scope X) : Constant s (fun _ => []) :=
  ⟨.skip,1,fun _ => ⟨rfl,le_refl _⟩⟩

theorem thenDo (a : Writes s t g) (b : Writes s u g) :
    Writes s (fun x => t x ++ u x) g := by
  obtain ⟨k,c,hc⟩ := a
  obtain ⟨l,d,hd⟩ := b
  refine ⟨k.seq l,c+d+1,fun x => ⟨by rw [Kernel.eval,(hc x).1,(hd x).1],?_⟩⟩
  rw [Kernel.steps,add_mul,add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (hc x).2 (hd x).2) (by omega)

theorem seq (a : Writes s t g) (b : Writes s u h) :
    Writes s (fun x => t x ++ u x) (fun x => g x + h x) :=
  (a.mono (fun _ => Nat.le_add_right _ _)).thenDo (b.mono (fun _ => Nat.le_add_left _ _))

theorem reverse (a : Writes s t g) : Writes s (fun x => undo (t x)) g := by
  obtain ⟨k,c,hc⟩ := a
  refine ⟨k.rev,4*c,fun x => ⟨by rw [Kernel.rev_eval,(hc x).1],?_⟩⟩
  rw [mul_assoc]
  exact (k.rev_steps _).trans (Nat.mul_le_mul_left _ (hc x).2)

theorem branch {c : X → Prop} [DecidablePred c] (hc : Known s (fun x => (decide (c x)).toNat))
    (ha : Writes (fun i : Subtype c => s i) (fun i => t i) (fun i => g i))
    (hb : Writes (fun i : {i // ¬ c i} => s i) (fun i => t i) (fun i => g i)) :
    Writes s t g := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,i,hi⟩ := ha
  obtain ⟨b,j,hj⟩ := hb
  refine ⟨.test v a b,i+j+v.weight+1,?_⟩
  intro x
  simp only [Kernel.eval,Kernel.steps,hv,add_mul,one_mul]
  by_cases h : c x
  · have hh := hi ⟨x,h⟩
    simp [h]
    exact ⟨hh.1,by nlinarith [hh.2]⟩
  · have hh := hj ⟨x,h⟩
    simp [h]
    exact ⟨hh.1,by nlinarith [hh.2]⟩

theorem each {v : Steps n → Tape} (hn : Known s n) (d : Bool)
    (hv : Writes (loop s n) v (fun j => g j.1)) :
    Writes s (repeatTape n d v) (fun x => n x * (g x + 1)) := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨k,c,hc⟩ := hv
  refine ⟨.forEach e d k,c+2+e.weight+1,?_⟩
  intro x
  constructor
  · rw [Kernel.eval,he,repeatTape]
    apply congrArg (fun f => (Kernel.indices (n x) d).flatMap f)
    funext j
    exact (hc ⟨x,j⟩).1
  · rw [Kernel.steps,he]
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

theorem times {v : Steps n → Tape} (hn : Known s n) (d : Bool) (hv : Constant (loop s n) v) :
    Writes s (repeatTape n d v) n := by
  simpa only [zero_add,mul_one] using each (g := fun _ => 0) hn d hv

end Writes
end LinearQFT.Control
