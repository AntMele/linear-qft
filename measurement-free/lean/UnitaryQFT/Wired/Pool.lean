import UnitaryQFT.Wired.Refine

/-! A layout may reserve more space than a circuit actually uses. The extra wires are spectators. This allows a fixed stride when printing an array of calls. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {a b n g : ℕ}

theorem layout_ext {p q : Place A n a} (hd : ∀ i, p.data i = q.data i)
    (ha : ∀ i, p.aux i = q.aux i) : p = q := by
  cases p
  cases q
  congr 1
  · exact funext hd
  · ext i
    exact congrArg Fin.val (ha i)

def reserve (c : Circuit A) (b : ℕ) (h : c.aux ≤ b) : Circuit A :=
  ⟨b,fun p => c.emit (p.take h)⟩

theorem Has.reserve {c : Circuit A} {U : Sq A} (hc : Has c U) (b : ℕ) (h : c.aux ≤ b) :
    Has (Wired.reserve c b h) U := by
  refine ⟨fun p x hx => hc.entry _ _ (hx.take h),fun p => ?_⟩
  apply (hc.keeps (p.take h)).change
  exact fun k hk => ⟨hk.1,fun j => hk.2 (j.castLE h)⟩

theorem Size.reserve {c : Circuit A} (hc : Size c g) (b : ℕ) (h : c.aux ≤ b) (hb : b ≤ g) :
    Size (Wired.reserve c b h) g := ⟨hb,fun p => hc.length (p.take h)⟩

theorem Has.replace {t c : Circuit A} {U : Sq A} (hc : Has c U)
    (h : c.aux ≤ t.aux)
    (he : ∀ {n : ℕ} (p : Place A n t.aux), t.emit p = c.emit (p.take h)) :
    Has t U := by
  constructor
  · intro n p x hx i j
    rw [he]
    exact hc.entry _ _ (hx.take h) _ _
  · intro n p
    rw [he]
    exact (hc.reserve _ h).keeps p

def slice (p : Place A n b) (a i : ℕ) (h : i*a+a ≤ b) : Place A n a where
  data := p.data
  one := p.one
  aux := (Fin.natAddEmb (i*a)).trans ((Fin.castLEEmb h).trans p.aux)
  sep j _ := p.sep j _

def pool (b k : ℕ) (f : Fin k → Circuit A) (h : ∀ i, (f i).aux ≤ b) : Circuit A :=
  ⟨k*b,fun p => (List.finRange k).flatMap fun i =>
    (f i).emit ((slice p b i.val (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)).take (h i))⟩

theorem pool_zero (b : ℕ) (f : Fin 0 → Circuit A) (h : ∀ i, (f i).aux ≤ b) :
    pool b 0 f h = empty _ := by
  have ht (a : ℕ) (u : a = 0) : Circuit.mk (A:=A) a (fun _ => []) = empty _ := by
    subst a
    rfl
  change Circuit.mk (A:=A) (0*b) (fun _ => []) = empty _
  exact ht _ (Nat.zero_mul _)

theorem pool_size {k : ℕ} {f : Fin k → Circuit A} (h : ∀ i, (f i).aux ≤ b)
    (hc : ∀ i, Size (f i) g) (hg : b ≤ g) :
    Size (pool b k f h) (k*g) := by
  refine ⟨Nat.mul_le_mul_left k hg,fun p => ?_⟩
  rename_i n
  have he (l : List (Fin k)) (t : Fin k → List (Gate n)) (hh : ∀ i, (t i).length ≤ g) :
      (l.flatMap t).length ≤ l.length*g := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (hh j)
  refine le_trans (he (List.finRange k) _ ?_) (by simp)
  exact fun i => (hc i).length _

end UnitaryQFT.Preprocessing.Wired
