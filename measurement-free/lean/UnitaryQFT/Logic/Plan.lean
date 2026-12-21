import UnitaryQFT.Logic.Pack

/-! A plan computes a function into a fresh output register. Intermediate values remain available until the final use. The caller runs the inverse of the entire plan once. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

structure Plan (A B : Type) [Reg A] [Reg B] where
  extra : ℕ
  code : Circuit ((A × B) × Word extra)

variable {A B D R : Type} [Reg A] [Reg B] [Reg D] [Reg R]
  {a b d g h n : ℕ}

namespace Plan

structure Cost (p : Plan A B) (g : ℕ) : Prop where
  space : p.extra ≤ g
  gates : Size p.code g

variable {p : Plan A B}

theorem Cost.mono (hc : p.Cost g) (ht : g ≤ h) :
    p.Cost h := ⟨hc.space.trans ht,hc.gates.mono ht⟩

def pack (e : Pos R ≃ Fin n) (c : Circuit ((A × B) × R)) : Plan A B :=
  ⟨n,packRight e c⟩

def clean (c : Circuit (A × B)) : Plan A B :=
  ⟨0,left c (Word 0)⟩

def fromRead (e : Pos B ≃ Fin b) (r : Read A B) : Plan A B :=
  clean (copy e r)

theorem clean_cost {c : Circuit (A × B)} (hc : Size c g) : (clean c).Cost g :=
  ⟨Nat.zero_le _,hc.left _⟩

theorem read_cost (e : Pos B ≃ Fin b) (r : Read A B) :
    (fromRead e r).Cost (6*b) := clean_cost (copy_size e r)

theorem pack_cost {c : Circuit ((A × B) × R)} (hc : Size c g)
    (e : Pos R ≃ Fin n) (hn : n ≤ g) : (pack e c).Cost g := ⟨hn,packRight_size hc e⟩

def use (e : Pos B ≃ Fin b) (p : Plan A B) (c : Circuit B) : Circuit A :=
  hide e (hide (wordOrder p.extra) (around p.code (left (right c A) (Word p.extra))))

theorem use_size {c : Circuit B} (hp : p.Cost g) (hc : Size c h) (e : Pos B ≃ Fin b) :
    Size (p.use e c) (9*g+h+b) := by
  apply (((around_size hp.gates ((hc.right A).left (Word p.extra))).hide
    (wordOrder p.extra)).hide e).mono
  have := hp.space
  omega

variable [DecidableEq A] [DecidableEq B] {f : A → B}

def Computes (p : Plan A B) (f : A → B) : Prop :=
  ∃ F : (A × B) × Word p.extra → (A × B) × Word p.extra,
    Has p.code (move F) ∧ ∀ x, (F ((x,zeros B),zeros _)).1 = (x,f x)

theorem clean_has {c : Circuit (A × B)} {F : A × B → A × B}
    (hc : Has c (move F)) (hf : ∀ i, F (i,zeros B) = (i,f i)) : (clean c).Computes f :=
  ⟨_,hc.leftMove _,hf⟩

theorem read_has [Fintype A] [Fintype B] {r : Read A B}
    (hr : Reads r f) (e : Pos B ≃ Fin b) : (fromRead e r).Computes f :=
  clean_has (hr.copy e) (fun _ => Prod.ext rfl (xorSubset_zero _))

theorem pack_has [DecidableEq R] {c : Circuit ((A × B) × R)} {F : (A × B) × R → (A × B) × R}
    (hc : Has c (move F)) (e : Pos R ≃ Fin n)
    (hf : ∀ x, (F ((x,zeros B),zeros R)).1 = (x,f x)) : (pack e c).Computes f := by
  refine ⟨_,pack_move hc e,?_⟩
  intro x
  change (F ((x,zeros B),(word e).symm (zeros (Word n)))).1 = _
  rw [unpack_zero,hf]

theorem Computes.use [Fintype A] [Fintype B] {c : Circuit B} {U : Sq B}
    (hp : p.Computes f) (hc : Has c U) (e : Pos B ≃ Fin b) :
    Has (p.use e c) (diagonal fun x => U (f x) (f x)) := by
  obtain ⟨F,hF,h⟩ := hp
  have he := ((around_has hF ((hc.right A).left (Word p.extra))).hide
    (wordOrder p.extra)).hide e
  convert he using 1
  ext i j
  have hf (x : A) : F ((x,zeros B),zeros _) = ((x,f x),(F ((x,zeros B),zeros _)).2) :=
    Prod.ext (h x) rfl
  simp only [submatrix_apply]
  rw [hf i,hf j,onLeft_apply,onRight_apply]
  by_cases hij : i = j <;> simp [hij]

theorem Computes.diag [Fintype A] [Fintype B] {c : Circuit B} {u : B → ℂ}
    (hp : p.Computes f) (hc : Has c (diagonal u)) (e : Pos B ≃ Fin b) :
    Has (p.use e c) (diagonal fun x => u (f x)) := by
  simpa only [diagonal_apply_eq] using hp.use hc e

end Plan

end UnitaryQFT.Preprocessing.Wired
