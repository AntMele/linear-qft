import LinearQFT.Compiler.Step

/-! Split an angle into short binary strings and include their doubles in the bank. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

def angle (a p : ℕ) := χ (a : Word p)

theorem angle_zero (a : ℕ) : angle a 0 = 1 := by
  have he : (a : Word 0) = 0 := by
    apply ZMod.val_injective _
    have hh := ZMod.val_lt (a : Word 0)
    simp at hh
    simpa using hh
  rw [angle,he,χ_zero]

theorem angle_twice (a p : ℕ) : angle a (p+1) ^ 2 = angle a p := by
  simp only [angle,sq,χ_nat,← turn_add]
  congr 1
  rw [pow_succ]
  ring

theorem plain (S : Bank) : Sim S (Process.single (phase 1)) 0 0 := by
  have he : phase 1 = 1 := by ext i j; simp [phase,amp,diagonal_apply,Matrix.one_apply]
  rw [he]
  exact .fixed (.coherent .skip)

theorem ladder {I : Type} [Fintype I] [DecidableEq I] (C : Phases I) (a p : ℕ)
    (f : Fin p ↪ I) (hf : ∀ j, C.z (f j) = angle a (j.val+1)) :
    Sim C.pack (Process.single (phase (angle a p))) 0 1 := by
  induction p generalizing I with
  | zero =>
    rw [angle_zero]
    exact (plain _).mono le_rfl (Nat.zero_le _)
  | succ p ih =>
    let i := f (Fin.last p)
    have he : C.z i = angle a (p+1) := hf (Fin.last p)
    let e : Fin p ↪ ExceptAt i :=
      ⟨fun j => ⟨f j.castSucc,fun h => Fin.castSucc_ne_last j (f.injective h)⟩,
        fun _ _ h => Fin.castSucc_injective _ (f.injective (congrArg Subtype.val h))⟩
    rw [← he]
    apply C.step
    rw [he,angle_twice]
    exact ih _ e (fun j => hf j.castSucc)

abbrev Keys (P u : ℕ) := Fin P × Fin (2^u)

def grid (P u : ℕ) : Phases (Keys P u) :=
  ⟨fun i => angle i.2.val (i.1.val+1),fun _ => norm_χ _⟩

theorem short {P p a u : ℕ} (hp : p ≤ P) (ha : a < 2^u) :
    Sim (grid P u).pack (Process.single (phase (angle a p))) 0 1 :=
  ladder _ _ _ ⟨fun j => (Fin.castLE hp j,⟨a,ha⟩), fun _ _ h =>
    Fin.ext (congrArg (fun z : Keys P u => z.1.val) h)⟩ (fun _ => rfl)

theorem chunks {P u p : ℕ} (hp : p ≤ P) (a k : ℕ) (hk : p ≤ k*u) :
    Sim (grid P u).pack (Process.single (phase (angle a p))) 0 k := by
  induction k generalizing a p with
  | zero =>
    rw [zero_mul] at hk
    rw [Nat.eq_zero_of_le_zero hk,angle_zero]
    exact plain _
  | succ k ih =>
    by_cases h : p ≤ u
    · have he : angle (a % 2^p) p = angle a p := by
        rw [angle,χ_nat,angle,χ_truncate]
      rw [← he]
      exact (short hp ((Nat.mod_lt _ (by positivity)).trans_le
        (Nat.pow_le_pow_right (by decide) h))).mono le_rfl (by omega)
    rw [Nat.succ_mul] at hk
    let l := a % 2^u
    let z := a / 2^u
    have hz : p-u ≤ P := by omega
    have he : phase (angle a p) =
        phase (angle z (p-u)) * phase (angle l p) := by
      have hh : (a : Word p) = scaled p (p-u) z + (l : Word p) := by
        have hn : 2^u*z+l = a := Nat.div_add_mod a (2^u)
        simpa [scaled,show p-(p-u) = u by omega] using
          congrArg (Nat.cast : ℕ → Word p) hn.symm
      rw [angle,hh,χ_add,χ_scaled (by omega)]
      ext i j
      rw [phase,phase,phase,diagonal_mul_diagonal]
      cases i <;> simp [amp,angle,diagonal_apply,mul_comm]
    rw [he,add_comm k 1]
    exact (short hp (Nat.mod_lt _ (by positivity))).single_mul (ih hz z (by omega))

theorem all_rotations (P u k : ℕ) (h : P ≤ k*u) : Rotations (grid P u).pack P k := by
  intro p t hp
  have hh := chunks hp t.val k (hp.trans h)
  simp only [angle,ZMod.natCast_zmod_val] at hh
  exact hh.mono (by decide) le_rfl

end LinearQFT.Compiler
