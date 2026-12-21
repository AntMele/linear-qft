import UnitaryQFT.Classical.GateCompile

/-! A concrete time-ordered instruction list with data on the first
wires in any specified order. All remaining wires start and end at zero. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix

variable {A : Type} [Reg A] {n a w : ℕ}

theorem Assembly.Holds.injective {p : Assembly.Layout A n a} {x : A → Fin n → Bool}
    (hx : Assembly.Holds p x) : Function.Injective x := by
  intro y z h
  apply bit_ext
  intro i
  rw [←hx.read,←hx.read,h]

theorem Assembly.Holds.move_iso [Fintype A] {p : Assembly.Layout A n a}
    {x : A → Fin n → Bool} (hx : Assembly.Holds p x) : IsIso (move x) := by
  classical
  apply isIso_gram
  ext i j
  rw [move_col, Matrix.conjTranspose_apply,Matrix.one_apply]
  by_cases h : i = j
  · simp [move,h]
  · have hh : x j ≠ x i := fun e => h (hx.injective e.symm)
    simp [move,h,hh]

def initial (e : Pos A ≃ Fin w) (a : ℕ) : Assembly.Layout A (w+a) a where
  data i := finSumFinEquiv (.inl (e i))
  one := fun _ _ h => e.injective (Sum.inl.inj (finSumFinEquiv.injective h))
  aux := Function.Embedding.inr.trans finSumFinEquiv.toEmbedding
  sep i j h := by
    change finSumFinEquiv (.inl (e i)) = finSumFinEquiv (.inr j) at h
    cases finSumFinEquiv.injective h

def config (e : Pos A ≃ Fin w) (a : ℕ) (x : A) (j : Fin (w+a)) : Bool :=
  Sum.elim (fun i => atBit x (e.symm i)) (fun _ => false) (finSumFinEquiv.symm j)

theorem initial_holds (e : Pos A ≃ Fin w) (a : ℕ) :
    Assembly.Holds (initial e a) (config e a) where
  read y i := by
    change config e a y (finSumFinEquiv (.inl (e i))) = _
    rw [config,Equiv.symm_apply_apply,Sum.elim_inl,Equiv.symm_apply_apply]
  extra y z j hj := by
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i =>
      obtain ⟨k,rfl⟩ := e.surjective i
      exact False.elim (hj k rfl)
    | inr i => simp only [config,Equiv.symm_apply_apply,Sum.elim_inr]
  clean y j := by
    change config e a y (finSumFinEquiv (.inr j)) = _
    rw [config,Equiv.symm_apply_apply,Sum.elim_inr]

def loadWith (e : Pos A ≃ Fin w) (a : ℕ) : Op A (Fin (w+a) → Bool) := move (config e a)

def load (A : Type) [Reg A] (a : ℕ) : Op A (Fin (width A+a) → Bool) :=
  loadWith (Assembly.pos A) a

variable [Fintype A]

theorem loadWith_iso (e : Pos A ≃ Fin w) (a : ℕ) : IsIso (loadWith e a) :=
  (initial_holds e a).move_iso

theorem load_iso (A : Type) [Reg A] [Fintype A] (a : ℕ) : IsIso (load A a) :=
  loadWith_iso (Assembly.pos A) a

variable [DecidableEq A] {U : Sq A} {g : ℕ}

theorem gate_list_with (e : Pos A ≃ Fin w) (h : Alphabet U g a) :
    ∃ l : List (Gate (w+a)), l.length ≤ g ∧ run l * loadWith e a = loadWith e a * U := by
  obtain ⟨l,hl,he⟩ := Assembly.compile h (initial e a)
  exact ⟨l,hl,he _ (initial_holds e a)⟩

theorem gate_list (h : Alphabet U g a) :
    ∃ l : List (Gate (width A+a)), l.length ≤ g ∧ run l * load A a = load A a * U :=
  gate_list_with (Assembly.pos A) h

end UnitaryQFT.Preprocessing
