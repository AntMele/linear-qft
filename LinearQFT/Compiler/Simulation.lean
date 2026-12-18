import LinearQFT.Compiler.Moment

/-!
A simulation keeps the original outcome and a refinement index. Each
successful refinement is proportional to the specified matrix, for every
input vector. A zero coefficient marks an uncontrolled branch. The
physical action on such branches must still be a circuit of bounded cost.
-/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

structure Bank where
  W : Type
  [reg : Reg W]
  [fin : Fintype W]
  [dec : DecidableEq W]
  Profile : Type
  state : Profile → Ket W
  unit : ∀ s, len (state s) = 1
  empty : Profile → ℕ

attribute [instance] Bank.reg Bank.fin Bank.dec

def Bank.value (S : Bank) (s : S.Profile) (t : ℕ) := credit (S.empty s) t

def stepPrice := 2048

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C]

/-- The extra labels and physical operators, before imposing any bounds. -/
structure Refinement (S : Bank) (F : Process A B) where
  J : F.Outcome → Type
  [finite : ∀ i, Fintype (J i)]
  op : ∀ i, J i → Op (A × S.W) (B × S.W)
  coeff : ∀ i, J i → ℂ
  next : ∀ i, J i → S.Profile
  left : ∀ i, J i → ℕ

attribute [instance] Refinement.finite

variable {S : Bank} {F : Process A B} {s : S.Profile} {t g r : ℕ}

namespace Refinement

def process (a : Refinement S F) : Process (A × S.W) (B × S.W) :=
  ⟨Σ i, a.J i, fun x => a.op x.1 x.2⟩

def cost (a : Refinement S F) (t g : ℕ) (x : a.process.Outcome) :=
  g + stepPrice*(t-a.left x.1 x.2)

def mass (a : Refinement S F) (i : F.Outcome) (j : a.J i) := ‖a.coeff i j‖^2

def value (a : Refinement S F) (i : F.Outcome) (j : a.J i) :=
  S.value (a.next i j) (a.left i j)

end Refinement

structure Valid (a : Refinement S F) (s : S.Profile) (t g r : ℕ) : Prop where
  physical : Runtime a.process (a.cost t g)
  budget : ∀ i j, a.left i j ≤ t
  exact : ∀ i j, a.coeff i j ≠ 0 →
    a.op i j * appendKet A (S.state s) =
      a.coeff i j • (appendKet B (S.state (a.next i j)) * F.K i)
  moment : ∀ i, Moment (a.mass i) (a.value i) ((4:ℝ)^r * S.value s t)

def Sim (S : Bank) (F : Process A B) (g r : ℕ) : Prop :=
  ∀ s t, ∃ a : Refinement S F, Valid a s t g r

theorem Valid.mono {a : Refinement S F} {g' r' : ℕ} (h : Valid a s t g r)
    (hg : g ≤ g') (hr : r ≤ r') : Valid a s t g' r' := by
  refine ⟨h.physical.mono (fun _ => Nat.add_le_add_right hg _),h.budget,h.exact,fun i =>
    (h.moment i).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (credit_pos _ _).le

theorem Sim.mono {g' r' : ℕ} (h : Sim S F g r) (hg : g ≤ g') (hr : r ≤ r') :
    Sim S F g' r' := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  exact ⟨a,ha.mono hg hr⟩

end LinearQFT.Compiler
