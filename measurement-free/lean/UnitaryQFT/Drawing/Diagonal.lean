import UnitaryQFT.Drawing.Merge
import UnitaryQFT.Series.Circuit
import UnitaryQFT.Wired.Guard

/-! Circuit operations for diagonal zero blocks. Each operation produces the gate list along with its semantics and resource bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g s t j h : ℕ}


structure Certified (P : Circuit A → Prop) (g : ℕ) where
  circuit : Circuit A
  works : P circuit
  cost : Size circuit g

abbrev Block (f : A → ℂ) (g : ℕ) := Certified (fun c : Circuit A => Has c (diagonal f)) g

namespace Block
variable {f v : A → ℂ} {u : B → ℂ} {t : A → B}

@[inline] def bound (x : Block f g) (ht : g ≤ n) : Block f n :=
  ⟨x.circuit,x.works,x.cost.mono ht⟩

@[inline] def same (x : Block f g) (ht : ∀ i, f i = v i) : Block v g :=
  ⟨x.circuit,(funext ht) ▸ x.works,x.cost⟩

@[inline] def prod (x : Block f g) (y : Block v n) :
    Block (fun a => f a*v a) (g+n) :=
  ⟨seq x.circuit y.circuit, by
    have hh := x.works.seq y.works
    rw [diagonal_mul_diagonal] at hh
    simpa only [mul_comm] using hh,
    x.cost.seq y.cost⟩

@[inline] def pull (y : Block u g) (e : Pos B ≃ Fin b) (x : Code t n) :
    Block (fun a => u (t a)) (9*n+g+b) :=
  ⟨x.plan.use e y.circuit, x.correct.diag y.works e, Plan.use_size x.cost y.cost e⟩

@[inline] def star (x : Block f g) : Block (fun z => conj (f z)) (7*g) :=
  ⟨adj x.circuit,by
    have hh := x.works.adj
    rw [diagonal_conjTranspose] at hh
    exact hh,x.cost.adj⟩

@[inline] def average {u : A × B → ℂ} (x : Block u g) (e : Pos B ≃ Fin b) :
    Block (fun a => avg (fun y => u (a,y))) (g+9*b) :=
  ⟨Payloads.averageOver e x.circuit,by
    have hh := Payloads.over_has x.works e
    have he : Fintype.card B = 2^b := (Fintype.card_congr (word e)).trans (card_word _)
    simpa only [Sampling.avg,he,Nat.cast_pow,Nat.cast_ofNat] using hh,Payloads.over_size x.cost e⟩

@[inline] def amp (x : Block f g) (e : Pos A ≃ Fin a) :
    Block (fun z => Inner.poly (f z)) (891*g+129) :=
  ⟨amplifyList e x.circuit, Inner.poly_has e x.works, x.cost.amplifyList e⟩

@[inline] def scaled (x : Block f g) : Block (fun z => f z/2) (g+4) :=
  (x.prod (⟨half A,half_has A,half_size A⟩ : Block (fun _ : A => 1/2) 4)).same
    fun _ => by ring

def flags (f : A → Series.Flag) (c : Code f g) :
    Block (fun x => Series.flagAmp (f x)) (9*g+518) :=
  ⟨c.plan.use Series.flagOrder Series.readFlag,
    c.correct.diag Series.readFlag_has Series.flagOrder,
    Plan.use_size c.cost Series.readFlag_size Series.flagOrder⟩

end Block

end Drawing

end UnitaryQFT.Preprocessing.Wired
