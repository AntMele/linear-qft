import UnitaryQFT.Wired.Basic

/-! Sequential multiplication with fresh work registers. A path that leaves an error in the first work register cannot return through the second circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {a b n g h : ℕ}

def fst (p : Place A n (a+b)) : Place A n a where
  data := p.data
  one := p.one
  aux := (Fin.castAddEmb b).trans p.aux
  sep i _ := p.sep i _

def snd (p : Place A n (a+b)) : Place A n b where
  data := p.data
  one := p.one
  aux := (Fin.natAddEmb a).trans p.aux
  sep i _ := p.sep i _

theorem hfst {p : Place A n (a+b)} {x : A → State n} (hx : Holds p x) :
    Holds (fst p) x := ⟨hx.read,hx.extra,fun y _ => hx.clean y _⟩

theorem hsnd {p : Place A n (a+b)} {x : A → State n} (hx : Holds p x) :
    Holds (snd p) x := ⟨hx.read,hx.extra,fun y _ => hx.clean y _⟩

theorem sep (p : Place A n (a+b)) (i : Fin a) (j : Fin b) :
    (fst p).aux i ≠ (snd p).aux j := by
  intro h
  have he := p.aux.injective h
  change Fin.castAdd b i = Fin.natAdd a j at he
  have hh := congrArg Fin.val he
  simp at hh
  omega

variable {c t : Circuit A} {U V : Sq A}

def seq (c t : Circuit A) : Circuit A :=
  ⟨c.aux+t.aux,fun p => c.emit (fst p) ++ t.emit (snd p)⟩

theorem Size.seq (hc : Size c g) (ht : Size t h) : Size (Wired.seq c t) (g+h) := by
  refine ⟨Nat.add_le_add hc.space ht.space,fun p => ?_⟩
  dsimp only [Wired.seq]
  rw [List.length_append]
  exact Nat.add_le_add (hc.length _) (ht.length _)

theorem intermediate (p : Place A n (a+b)) {x : A → State n} (hx : Holds p x)
    {R S : Sq (State n)} (hr : Keeps (fst p) R) (hs : Keeps (snd p) S)
    (i j : A) (z : State n) (hu : S (x i) z * R z (x j) ≠ 0) : ∃ k, x k = z := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hu
  let k := Reg.enc.symm fun u => z (p.data u)
  refine ⟨k,?_⟩
  funext l
  by_cases hd : ∃ u, p.data u = l
  · obtain ⟨u,rfl⟩ := hd
    rw [hx.read]
    simp [atBit,k]
  have he := not_exists.mp hd
  by_cases hw : ∃ u, (fst p).aux u = l
  · obtain ⟨u,hu⟩ := hw
    have hv : Outside (snd p) l := ⟨he, fun v hv => sep p u v (hu.trans hv.symm)⟩
    exact (hx.extra _ i l he).trans (hs _ _ h₁ l hv)
  · exact (hx.extra _ j l he).trans (hr _ _ h₂ l ⟨he,not_exists.mp hw⟩).symm

theorem Has.seq [Fintype A] (hc : Has c U) (ht : Has t V) : Has (Wired.seq c t) (V*U) := by
  constructor
  · intro n p x hx i j
    dsimp only [Wired.seq]
    rw [run_append,Matrix.mul_apply,Matrix.mul_apply]
    have hz (z : State n) (_ : z ∈ univ) (hn : z ∉ univ.image x) :
        run (t.emit (snd p)) (x i) z * run (c.emit (fst p)) z (x j) = 0 := by
      by_contra he
      obtain ⟨k,rfl⟩ := intermediate p hx (hc.keeps _) (ht.keeps _) i j z he
      exact hn (mem_image_of_mem _ (mem_univ k))
    rw [←sum_subset (subset_univ _) hz,sum_image hx.injective.injOn]
    exact sum_congr rfl fun k _ => congrArg₂ (· * ·)
      (ht.entry _ _ (hsnd hx) i k) (hc.entry _ _ (hfst hx) k j)
  · intro n p
    dsimp only [Wired.seq]
    rw [run_append]
    exact ((ht.keeps (snd p)).change (q:=p) (fun _ hk => ⟨hk.1,fun _ => hk.2 _⟩)).mul
      ((hc.keeps (fst p)).change (q:=p) (fun _ hk => ⟨hk.1,fun _ => hk.2 _⟩))

end UnitaryQFT.Preprocessing.Wired
