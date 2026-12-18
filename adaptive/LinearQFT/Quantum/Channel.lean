import LinearQFT.Quantum.Distance

/-!
Finite quantum channels in Kraus form. A recorded measurement outcome may select
the subsequent channel. We sum **all** branches, including unsuccessful ones.
-/

noncomputable section
namespace LinearQFT

open Matrix Finset

/-- A finite family of branch operators. -/
structure Process (A B : Type) where
  Outcome : Type
  [finite : Fintype Outcome]
  K : Outcome → Op A B

attribute [instance] Process.finite

namespace Process
variable {A B C R : Type}

def single (U : Op A B) : Process A B := ⟨Unit, fun _ => U⟩
def withRef (F : Process A B) (R : Type) [DecidableEq R] :
    Process (A × R) (B × R) := ⟨F.Outcome, fun i => onLeft (F.K i) R⟩

/-- Apply the controlled continuation and discard the measurement history. -/
def bind [Fintype B] (F : Process A B) (G : F.Outcome → Process B C) : Process A C :=
  ⟨Σ i, (G i).Outcome, fun ⟨i,j⟩ => (G i).K j * F.K i⟩

def seq [Fintype B] (F : Process A B) (G : Process B C) : Process A C :=
  F.bind fun _ => G

def act [Fintype A] (F : Process A B) (X : Sq A) : Sq B :=
  ∑ i, F.K i * X * (F.K i)ᴴ

def dual [Fintype B] (F : Process A B) (M : Sq B) : Sq A :=
  ∑ i, (F.K i)ᴴ * M * F.K i

/-- Trace preservation, in its equivalent column-vector form. -/
def TP [Fintype A] [Fintype B] (F : Process A B) : Prop :=
  ∀ x, ∑ i, len (F.K i *ᵥ x) ^ 2 = len x ^ 2

/-- Completely bounded trace norm of the difference at most ε.
The test matrices have arbitrary complex entries. -/
def DiamondLE [Fintype A] [Fintype B] (F G : Process A B) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Sq (A × R)), TraceLE X 1 →
    TraceLE ((F.withRef R).act X - (G.withRef R).act X) ε

@[simp] theorem single_ref (U : Op A B) (R : Type) [DecidableEq R] :
    (single U).withRef R = single (onLeft U R) := rfl

theorem bind_ref [Fintype B] (F : Process A B) (G : F.Outcome → Process B C)
    (R : Type) [Fintype R] [DecidableEq R] :
    (F.bind G).withRef R = (F.withRef R).bind (fun i => (G i).withRef R) := by
  unfold withRef bind
  congr 1
  funext ⟨i,j⟩
  change onLeft ((G i).K j * F.K i) R = onLeft ((G i).K j) R * onLeft (F.K i) R
  simpa only [one_mul] using Matrix.mul_kronecker_mul ((G i).K j) (F.K i)
    (1 : Sq R) (1 : Sq R)

section
variable [Fintype A]

@[simp] theorem single_act (U : Op A B) (X : Sq A) :
    (single U).act X = U * X * Uᴴ := by
  change (∑ _ : Unit, U * X * Uᴴ) = _
  simp

theorem act_sub (F : Process A B) (X Y : Sq A) : F.act (X - Y) = F.act X - F.act Y := by
  simp only [act, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

theorem act_add (F : Process A B) (X Y : Sq A) : F.act (X + Y) = F.act X + F.act Y := by
  simp only [act, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]

theorem act_smul (F : Process A B) (z : ℂ) (X : Sq A) : F.act (z • X) = z • F.act X := by
  simp only [act, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem act_sum (F : Process A B) {ι : Type} (s : Finset ι) (X : ι → Sq A) :
    F.act (∑ i ∈ s, X i) = ∑ i ∈ s, F.act (X i) := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul]
  rw [sum_comm]

variable [Fintype B]

theorem TP.single {U : Op A B} (h : IsIso U) : (Process.single U).TP := by
  intro x
  change (∑ _ : Unit, len (U *ᵥ x) ^ 2) = _
  simp [h x]

theorem TP.withRef {F : Process A B} (h : F.TP) (R : Type) [Fintype R] [DecidableEq R] :
    (F.withRef R).TP := by
  intro x
  change (∑ i, len (onLeft (F.K i) R *ᵥ x) ^ 2) = _
  simp only [len_sq_fibers, onLeft_mulVec]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => h (fun i => x (i,r))

theorem TP.bind [Fintype C] {F : Process A B} {G : F.Outcome → Process B C}
    (h : F.TP) (hg : ∀ i, (G i).TP) : (F.bind G).TP := by
  intro x
  change (∑ p : Σ i, (G i).Outcome, len (((G p.1).K p.2 * F.K p.1) *ᵥ x) ^ 2) = _
  rw [Fintype.sum_sigma]
  simp only [← mulVec_mulVec]
  rw [← h x]
  exact sum_congr rfl fun i _ => hg i _

theorem bind_act (F : Process A B) (G : F.Outcome → Process B C) (X : Sq A) :
    (F.bind G).act X = ∑ i, (G i).act (F.K i * X * (F.K i)ᴴ) := by
  change (∑ p : Σ i, (G i).Outcome, (G p.1).K p.2 * F.K p.1 * X *
    ((G p.1).K p.2 * F.K p.1)ᴴ) = _
  simp only [Fintype.sum_sigma, act, conjTranspose_mul, Matrix.mul_assoc]

theorem seq_act (F : Process A B) (G : Process B C) (X : Sq A) :
    (F.seq G).act X = G.act (F.act X) := by
  rw [seq, bind_act, ← act_sum]
  rfl

theorem trace_dual (F : Process A B) (X : Sq A) (M : Sq B) :
    (M * F.act X).trace = (F.dual M * X).trace := by
  simp only [act, dual, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul_cycle']
  simp only [Matrix.mul_assoc]

theorem TP.dual {F : Process A B} (h : F.TP) {M : Sq B} (hm : OpLE M 1) :
    OpLE (F.dual M) 1 := by
  apply opLE_of_pair _ zero_le_one
  intro x y
  simp only [Process.dual, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, len (F.K i *ᵥ x) * len (F.K i *ᵥ y) := by
      refine sum_le_sum fun i _ => ?_
      rw [dotProduct_mulVec, ← star_mulVec]
      simpa only [one_mul] using hm.pair (F.K i *ᵥ x) (F.K i *ᵥ y)
    _ ≤ _ := by
      simpa only [h x, h y, Real.sqrt_sq (len_nonneg _)] using
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => len (F.K i *ᵥ x))
          (fun i => len (F.K i *ᵥ y))

theorem TP.contract {F : Process A B} (h : F.TP) {X : Sq A} {d : ℝ}
    (hx : TraceLE X d) : TraceLE (F.act X) d := by
  intro M hm
  rw [trace_dual]
  exact hx _ (h.dual hm)

theorem DiamondLE.triangle {F G H : Process A B} {d e : ℝ}
    (h : DiamondLE F G d) (k : DiamondLE G H e) : DiamondLE F H (d+e) :=
  fun R _ _ X hx => (h R X hx).triangle (k R X hx)

theorem DiamondLE.mono {F G : Process A B} {d e : ℝ}
    (h : DiamondLE F G d) (k : d ≤ e) : DiamondLE F G e :=
  fun R _ _ X hx => (h R X hx).mono k

theorem DiamondLE.unitaries {U V : Op A B} {d : ℝ} (hu : IsIso U)
    (hv : IsIso V) (hne : Near U V d) (hd : 0 ≤ d) :
    DiamondLE (single U) (single V) (2*d) := by
  intro R _ _ X hx
  rw [single_ref, single_ref, single_act, single_act]
  exact hx.between (hu.onLeft R) (hv.onLeft R) (hne.onLeft hd R) hd

end
end Process
end LinearQFT
