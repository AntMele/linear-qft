import UnitaryQFT.Amplifier.Generate

/-! Gate-list templates. The caller supplies the physical locations of the data and work wires. Each rule specifies the matrix entries with the work wires set to zero on both sides, and preserves every other wire. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] {n a b : ℕ}

abbrev Place (A : Type) [Reg A] (n a : ℕ) := Preprocessing.Assembly.Layout A n a

structure Circuit (A : Type) [Reg A] where
  aux : ℕ
  emit : ∀ {n : ℕ}, Place A n aux → List (Gate n)

def Outside (p : Place A n a) (k : Fin n) : Prop :=
  (∀ i, p.data i ≠ k) ∧ (∀ j, p.aux j ≠ k)

def Keeps (p : Place A n a) (U : Sq (State n)) : Prop :=
  ∀ x y, U x y ≠ 0 → ∀ k, Outside p k → x k = y k

structure Has (c : Circuit A) (X : Sq A) : Prop where
  entry : ∀ {n : ℕ} (p : Place A n c.aux) (x : A → State n),
    Holds p x → ∀ i j, run (c.emit p) (x i) (x j) = X i j
  keeps : ∀ {n : ℕ} (p : Place A n c.aux), Keeps p (run (c.emit p))

structure Size (c : Circuit A) (g : ℕ) : Prop where
  space : c.aux ≤ g
  length : ∀ {n} (p : Place A n c.aux), (c.emit p).length ≤ g

def compile (c : Circuit A) (e : Pos A ≃ Fin n) := c.emit (initial e c.aux)

theorem Has.compile {c : Circuit A} {X : Sq A} (h : Has c X) (e : Pos A ≃ Fin n) :
    (run (Wired.compile c e)).submatrix (config e c.aux) (config e c.aux) = X :=
  Matrix.ext fun i j => h.entry _ _ (initial_holds e c.aux) i j

theorem Size.mono {c : Circuit A} {g h : ℕ} (hc : Size c g) (he : g ≤ h) :
    Size c h := ⟨hc.space.trans he,fun p => (hc.length p).trans he⟩

theorem Size.compile {c : Circuit A} {g : ℕ} (hc : Size c g) (e : Pos A ≃ Fin n) :
    (Wired.compile c e).length ≤ g := hc.length _

theorem Keeps.mul {p : Place A n a} {U V : Sq (State n)} (h : Keeps p U) (t : Keeps p V) :
    Keeps p (U * V) := by
  intro x y he k hk
  by_contra hn
  apply he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hx : U x z = 0
  · rw [hx,zero_mul]
  · have hy : V z y = 0 := by
      by_contra hy
      exact hn ((h _ _ hx k hk).trans (t _ _ hy k hk))
    rw [hy,mul_zero]

theorem Keeps.change {p : Place A n a} {q : Place B n b} {U : Sq (State n)}
    (h : Keeps p U) (t : ∀ k, Outside q k → Outside p k) : Keeps q U :=
  fun x y he k hk => h x y he k (t k hk)

theorem Keeps.one (p : Place A n a) : Keeps p 1 := by
  intro x y h k _
  by_cases he : x = y
  · rw [he]
  · exact False.elim (h (Matrix.one_apply_ne he))

def empty (A : Type) [Reg A] : Circuit A := ⟨0,fun _ => []⟩

theorem empty_has (A : Type) [Reg A] [DecidableEq A] :
    Has (empty A) 1 := by
  refine ⟨fun p x hx i j => ?_,fun p => Keeps.one p⟩
  simp only [empty,run,Matrix.one_apply,hx.injective.eq_iff]

theorem empty_size (A : Type) [Reg A] : Size (empty A) 0 :=
  ⟨le_rfl,fun _ => le_rfl⟩

end UnitaryQFT.Preprocessing.Wired
