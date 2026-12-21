import UnitaryQFT.Encoding.SelectorMux
import UnitaryQFT.Encoding.Signal

/-!
The signed zero block using the physical sampler and one call to a
local product circuit. The cost of evaluating the chosen payload
and its sign is supplied separately.
-/
noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {J R K : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a m s t b q c l r g v : ℕ}
    {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
    [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B]

def drawCost (Y : Type) [Reg Y] (c l r : ℕ) :=
  max (width Y+c+l) (2*(c+r)+20000)

theorem computed_decoder (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (hc : Computes (selector (a:=a) (m:=m) e s t rows) c)
    (F : Y → X → ℂ)
    (hr : Computes (fun z => loadValue (request e p z)) l)
    (hf : Computes (fun z => controlPair (request e p z)) r) :
    let d := drawCost Y c l r
    Decoded (budget a n k m + q) d d B F (signedMean s t rows p F) := by
  obtain ⟨w,hw⟩ := raw_wiring a n k m q
  have h := wired_cost hw e s t rows hc
  let d := fun i => request e p (wired w e s t rows i)
  have ht := route_cost (B:=B) (X:=X) (d:=d) (h.seq hr)
  have hu := signal_cost (X:=((X × Y) × B)) (d:=d) (h.seq hf)
  exact ⟨d,wired_sum w e s rows p hs F,ht.mono (by unfold drawCost;omega)
    (by unfold drawCost;omega),hu.mono (by unfold drawCost;omega) (by unfold drawCost;omega)⟩

theorem computed_average (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (hc : Computes (selector (a:=a) (m:=m) e s t rows) c)
    (hr : Computes (fun z => loadValue (request e p z)) l)
    (hf : Computes (fun z => controlPair (request e p z)) r)
    {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun y => F y.2 y.1))
    (hg : Gates 3 U g v) :
    let w := budget a n k m+q
    let d := drawCost Y c l r
    ∃ W, Alphabet W (9*(3*d+2*w+g)) (max d v) ∧
      zeroBlock (entrance X Y z w) W = diagonal (signedMean s t rows p F) := by
  obtain ⟨W,hW,he⟩ := decoded_realize hu hg (computed_decoder e s rows p hs hc F hr hf)
  exact ⟨W,Alphabet.of_gates hW,he⟩

end UnitaryQFT.Encoding.Sparse
