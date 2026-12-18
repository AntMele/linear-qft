import LinearQFT.Memory.Rows

/-!
The space assertion holds at every intermediate store, including the
interior of a loop and the point between two successive commands.
-/

namespace LinearQFT.Compact
open RAM RAM.Cmd DecodeRAM

/-- All the stores exposed during this run satisfy P. -/
def throughout (s : Shape Dim) (P : Mem → Prop) (l : Env) (a : Mem) : Code → Prop
  | .seq x y => throughout s P l a x ∧ throughout s P l (x.exec s l a) y
  | .branch t x y =>
    if t.eval s a l = 0 then throughout s P l a y else throughout s P l a x
  | .localReg v x body => throughout s P (Function.update l v (x.eval s a l)) a body
  | .loop v k body =>
    let f := fun i b => body.exec s (Function.update l v i) b
    (∀ i, i ≤ s.extent k → P (iter f a i)) ∧
    ∀ i, i < s.extent k → throughout s P (Function.update l v i) (iter f a i) body
  | c => P a ∧ P (c.exec s l a)

variable {s : Shape Dim} {base a : Mem} {l : Env} {c : Code}

theorem finite_stores (hc : single c = true) (ha : Fits base s a) (hl : l .layer = 0) :
    throughout s (Fits base s) l a c ∧ Fits base s (c.exec s l a) := by
  induction c generalizing a l with
  | idle => exact ⟨⟨ha,ha⟩,ha⟩
  | put b i j x =>
    have h := put_fits ha hl b i j x hc
    exact ⟨⟨ha,h⟩,h⟩
  | fill b i off n v k x =>
    have h := fill_fits ha hl b i off n v k x hc
    exact ⟨⟨ha,h⟩,h⟩
  | seq x y ih ih' =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ht,hb⟩ := ih hx ha hl
    obtain ⟨hu,hf⟩ := ih' hy hb hl
    exact ⟨⟨ht,hu⟩,hf⟩
  | branch t x y ih ih' =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hc
    rw [throughout,exec]
    split
    · exact ih' hy ha hl
    · exact ih hx ha hl
  | localReg v x body ih =>
    simp only [single,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [throughout,exec]
    exact ih hc.2 ha ((Function.update_of_ne (Ne.symm hc.1) _ _).trans hl)
  | loop v k body ih =>
    simp only [single,Bool.and_eq_true,decide_eq_true_eq] at hc
    let f := fun i b => body.exec s (Function.update l v i) b
    have hu (i : ℕ) : Function.update l v i .layer = 0 :=
      (Function.update_of_ne (Ne.symm hc.1) _ _).trans hl
    have he (n : ℕ) : Fits base s (iter f a n) := by
      induction n with
      | zero => exact ha
      | succ i hi => exact (ih hc.2 hi (hu i)).2
    exact ⟨⟨fun i _ => he i,fun i _ => (ih hc.2 (he i) (hu i)).1⟩,he _⟩

theorem pass_storage (ha : Fits base s a) :
    throughout s (Fits base s) (fun _ => 0) a advance ∧
    expand base s (pack s (advance.exec s (fun _ => 0) a)) =
      advance.exec s (fun _ => 0) a := by
  have h := finite_stores single_pass ha (l := fun _ => 0) rfl
  exact ⟨h.1,roundtrip h.2⟩

end LinearQFT.Compact
