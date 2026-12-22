import UnitaryQFT.Distant.Generate

/-! Each pair of phase tests uses the same labels. We collect the two window types and their common counter on the input side, keeping the labels fixed until the output test. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


abbrev Labels (c : Compact.Machine) (p : ℕ) := Panels.Tokens c p × Distant.Tickets p
abbrev Data (c : Compact.Machine) (p : ℕ) := ViewBits.Bundle p × Dims p × Labels c p
def labelOrder (c : Compact.Machine) (p : ℕ) :=
  joinOrder (Panels.tokenOrder c p) (Distant.ticketOrder p)
def countOrder (p : ℕ) := arr (wordOrder p) (Aligned.groupsOf p)
def dataOrder (c : Compact.Machine) (p : ℕ) :=
  joinOrder (ViewBits.pinsFor p) (joinOrder (countOrder p) (labelOrder c p))

def near (z : Data c p) : Panels.Input c p := ((Distant.locals z.2.1,z.1.1),z.2.2.1)
def far (z : Data c p) : Distant.Input p :=
  (z.1.2,z.2.1 (Distant.special p),z.2.2.2)

def charges (z : Data c p) :=
  Panels.amount (Panels.load c (near z)) + Distant.amount (far z)
noncomputable def test (pre : Bool) (z : Data c p) :=
  Panels.run pre (near z) * Distant.run pre (far z)

def data (X : Streams) (x : Dims p) (z : Labels c p) : Data c p :=
  (ViewBits.render p X,x,z)
noncomputable def draw (X Y : Streams) (x : Dims p) (z : Labels c p) :=
  test true (data X x z) * test false (data Y x z) / 2^charges (data X x z)

theorem norm_test (pre : Bool) (z : Data c p) : ‖test pre z‖ ≤ 1 := by
  rw [test,norm_mul]
  exact mul_le_one₀ (Panels.norm_test _ _) (norm_nonneg _) (Probes.Window.norm_test _ _ _ _)

theorem limits (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) :
    charges (data X x z) ≤ degree x * 2^p := by
  obtain ⟨hl,hr⟩ := (Distant.fits_iff x).mp hf
  have ha := Panels.bound c h.blocks ((Distant.locals_le x).trans hx) (ViewBits.extract p X) z.1
  have hb := Probes.debitBound (Distant.useFirst (Distant.far x) z.2)
  rw [Distant.used hr] at hb
  rw [(Distant.padding x).mpr hl,add_mul]
  exact add_le_add ha hb

theorem lower (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) {X : Streams} {z : Labels c p}
    (ht : test true (data X x z) ≠ 0) : 128*p*degree x ≤ charges (data X x z) := by
  obtain ⟨hl,hr⟩ := (Distant.fits_iff x).mp hf
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
  have ha := Panels.minimum c h.blocks ((Distant.locals_le x).trans hx)
    (X:=ViewBits.extract p X) (t:=z.1) h₁
  have hb := (Probes.Window.globalPart p).min_pair (X:=Probes.streams (ViewBits.pack (2^p) X))
    (z:=Distant.useFirst (Distant.far x) z.2) h₂
  rw [Distant.used hr] at hb
  rw [(Distant.padding x).mpr hl,mul_add]
  exact add_le_add ha hb

end Checks

end UnitaryQFT.Preprocessing.Wired
