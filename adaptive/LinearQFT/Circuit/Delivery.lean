import LinearQFT.Circuit.Round

/-! No batch is kept alive during the construction of its successor. -/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Resource Matrix Slot

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {p h P : ℕ}

theorem split_at_wire (p m j k : ℕ) (e : m = j+k) : Wiring (splitAt p m j k e) := by
  rintro (⟨i,r⟩|⟨i,r⟩)
  · exact ⟨((finCongr e).symm (finSumFinEquiv (Sum.inl i)),r),fun _ => rfl⟩
  · exact ⟨((finCongr e).symm (finSumFinEquiv (Sum.inr i)),r),fun _ => rfl⟩

theorem batch_wire (p h : ℕ) : Wiring (splitBatch p h) :=
  (split_at_wire _ _ _ _ _).trans ((Wiring.refl _).prod (split_at_wire _ _ _ _ _))

theorem pop_program (p k : ℕ) :
    Program P (pop A p k) 0 (width A+(k+1)*(2*p)) 0 := by
  have hw : Wiring (splitFirst p k) := Wiring.cons _ _
  have hx := (Program.layout (P := P) hw).right A
  refine (hx.seq (Program.layout (Wiring.assoc _ _ _).symm)).mono le_rfl ?_ le_rfl
  simp only [width_prod,wires_width,width_word,Nat.succ_mul k]
  omega

theorem feed_program {l : List (Slot p A)} (hl : AllFit P l) (k : ℕ) :
    Program P (feed k l) (k*(150*p)) (width A+k*(2*p)+3*p) 0 := by
  induction k generalizing l with
  | zero =>
    rw [feed]
    exact (Program.discard _ _).mono (by rw [wires_width]; omega)
      (by rw [wires_width]; omega) le_rfl
  | succ k ih =>
    rw [Nat.succ_mul k, Nat.succ_mul k]
    cases l with
    | nil =>
      rw [feed]
      exact (Program.discard _ _).mono (by rw [wires_width,Nat.succ_mul k]; nlinarith)
        (by rw [wires_width,Nat.succ_mul k]; omega) le_rfl
    | cons s t =>
      have hs := Program.left (hl s (List.mem_cons_self ..)) (Wires p k)
      have ht := ih (l := t) (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      exact ((pop_program _ _).seq (hs.seq ht)).mono (by omega)
        (by rw [wires_width,Nat.succ_mul k]; omega) le_rfl

set_option synthInstance.maxSize 512 in
theorem unpack_program (p h : ℕ) :
    Program P (unpack A p h) 0 (width A+(4*h)*(2*p)) 0 := by
  have hx := (Program.layout (P := P) (batch_wire p h)).right A
  have hy := Program.layout (P := P)
    (Wiring.assoc A (Wires p (2*h)) (Checks p h)).symm
  refine (hx.seq hy).mono le_rfl ?_ le_rfl
  simp only [width_prod, wires_width]
  apply max_le <;> exact le_of_eq (by ring)

theorem deliver_program {l : List (Slot p A)} (hl : AllFit P l) (h : ℕ) :
    Program P (deliver h l) (75*(4*h)*p) (width A+2*(4*h)*p+3*p) 0 := by
  have hc := (feed_program hl (2*h)).left (Checks p h)
  refine ((unpack_program _ _).seq hc).mono (le_of_eq (by ring)) ?_ le_rfl
  rw [checks_width]
  apply max_le
  · rw [show (4*h)*(2*p) = 2*(4*h)*p by ring]; omega
  · exact le_of_eq (by ring)

theorem step_program (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (C : Code h) (w : ℕ)
    {l : List (Slot p A)} (hl : AllFit P l) :
    Program P (Factory.step C w l) ((roundFactor w C.d+75)*(4*h)*p)
      (width A+3*(4*h)*p+3*p) ((4*h)*(2*p)) := by
  refine (((round_program h3 hp h1 C w).right A).seq (deliver_program hl h)).mono
    (le_of_eq (by ring)) ?_ le_rfl
  apply max_le
  · omega
  · nlinarith

end LinearQFT.Circuit
