import UnitaryQFT.Encoding.SelectorFamily
import UnitaryQFT.Encoding.SparseDecoder
import UnitaryQFT.Encoding.Mux

/-!
Physical wiring for the sparse seed. The proof of the average may
relabel uniformly random bits by an arbitrary bijection. The circuit
itself only uses a permutation of individual wires.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {J R K : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a m s t b q c l r : ℕ}

theorem raw_wiring (a n k m q : ℕ) :
    ∃ e : Word (budget a n k m + q) ≃ Raw a n k m × Word q, Wiring e := by
  have hw : width (Raw a n k m × Word q) = budget a n k m + q := by
    simp [Raw,Flags,Bits,budget]; ring
  rw [← hw]
  obtain ⟨e,he,_⟩ := word_wiring (Raw a n k m × Word q)
  exact ⟨e,he⟩

abbrev PanelInput (a n k q : ℕ) := Selection a n k × Word q

def wired (w : Word (budget a n k m + q) ≃ Raw a n k m × Word q)
    (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ) (rows : Finset J → Finset R)
    (i : Word (budget a n k m + q)) : PanelInput a n k q :=
  (selector e s t rows (w i).1,(w i).2)

theorem wired_cost {w : Word (budget a n k m + q) ≃ Raw a n k m × Word q} (hw : Wiring w)
    (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ) (rows : Finset J → Finset R)
    (hc : Computes (selector (a:=a) (m:=m) e s t rows) c) :
    Computes (wired w e s t rows) c := by
  have hp : Projection (fun i => w i) := fun j => .inr (hw j)
  exact (hc.pre (Projection.fst.comp hp)).pair (Computes.proj (Projection.snd.comp hp))

variable {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
    [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B]

def request (e : Cell J R K ↪ Fin n × Fin k)
    (p : Option (Term a J R K) → Word q → Bool × Y) (v : PanelInput a n k q) :=
  (assignedTerm e v.1).map (fun z => p z v.2)

omit [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y] [DecidableEq Y] in
theorem wired_sum (w : Word (budget a n k m + q) ≃ Raw a n k m × Word q)
    (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ) (rows : Finset J → Finset R)
    (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (F : Y → X → ℂ) (x : X) :
    (∑ i, lookup F (request e p (wired w e s t rows i)) x) =
      (2:ℂ)^(budget a n k m + q) * signedMean s t rows p F x := by
  let v := w.trans ((seedEquiv a n k m).prodCongr (Equiv.refl (Word q)))
  let f := fun u : Seed a n k m × Word q =>
    lookup F ((TermDraw e s t rows u.1).map (fun z => p z u.2)) x
  have he (i) : lookup F (request e p (wired w e s t rows i)) x = f (v i) := by
    simp only [wired,request,selector_correct]
    rfl
  simp_rw [he]
  rw [v.sum_comp f,← selector_sum e s rows p hs F x]
  exact ((splitSeed a n k m q).sum_comp f).symm

/-- Only loading and signing a decoded term remain as circuit inputs.
All rejection decisions, including the comparison, are already computed. -/
theorem wired_decoder (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (hc : Computes (selector (a:=a) (m:=m) e s t rows) c)
    (F : Y → X → ℂ)
    (hr : Gates 3 (multiplex (fun v => perm (route (X:=X) (B:=B) (request e p v)))) l r)
    (hf : Gates 3 (multiplex (fun v => onRight ((X × Y) × B) (flag (request e p v)))) l r) :
    let d := width (PanelInput a n k q)
    Decoded (budget a n k m + q) (l+2*c+3*d) (r+c+2*d) B F (signedMean s t rows p F) := by
  obtain ⟨w,hw⟩ := raw_wiring a n k m q
  have h := wired_cost hw e s t rows hc
  exact ⟨fun i => request e p (wired w e s t rows i),wired_sum w e s rows p hs F,
    computed_mux h hr,computed_mux h hf⟩

end UnitaryQFT.Encoding.Sparse
