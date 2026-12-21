import UnitaryQFT.Encoding.SelectorTerms
import UnitaryQFT.Encoding.RowBits

/-!
The actual skew matrix uses three cyclic groups. The encoder network
suffices to compute the occupied positions, including on the empty
input. Distance supplies the lower bound on their count for valid
terms. All counters have logarithmic width.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {J R K : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a m s t b : ℕ}

theorem compute_selector (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    {rows : Finset J → Finset R} (ho : Computes (rowIndicators rows) b)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) :
    Computes (selector (a:=a) (m:=m) e s t rows) (controlCost a n k m b) := by
  have hv := valid_compute (a:=a) (m:=m) s t e ho
  have hh := count_compute (a:=a) (m:=m) e ho
  have h := compute_acceptsSub hv hh (key_bounds e hs)
  have hc : Computes (fun x : Raw a n k m => decide ((rawSeed x).1 = 0)) 112 := by
    have hp (i : Fin 2) : Projection (fun u : Raw a n k m => bit u.1 i) :=
      fun _ => .inr ⟨.inl i,fun _ => rfl⟩
    have he := Computes.every (f := fun u : Raw a n k m => fun i : Fin 2 => !bit u.1 i)
      (fun i => (Computes.proj (hp i)).negate)
    convert he using 1
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · intro he i
      have hz : u.1.val = 0 := congrArg Fin.val he
      simp [bit,hz]
    · intro he
      have hz : u.1 = 0 := bit_ext fun i => by rw [at_word,at_word,he,bit_zero]
      apply Fin.ext
      change u.1.val = 0
      simp [hz]
  have hp : Projection (fun u : Raw a n k m => u.2.1) := Projection.fst.comp Projection.snd
  have hg := (compute_groups n k).pre (show Projection (fun u : Raw a n k m => u.2.2.1) from
    Projection.fst.comp (Projection.snd.comp Projection.snd))
  exact ((hc.pair h).pair ((Computes.proj hp).pair hg)).mono
    ((Nat.le_add_left _ _).trans (controlCost_le a m b e))

variable [Nonempty R] {O : Type} [Fintype O] [DecidableEq O] {c : ℕ}
    {A : Matrix O (Group R) ℤ}

theorem indicators_network (h : Network A c) :
    Computes (rowIndicators (occupied A)) (rowBudget R O c) := by
  have he : rowIndicators (occupied A) = rowBits A := by
    funext x
    change bitSet (occupied A (activeSet x)) = _
    rw [← rowBits_eq,bits_activeSet]
  rw [he]
  exact compute_rowBits h

variable {I : Type} [Fintype I] [Nonempty I] {α η : ℝ} {d C : ℕ}
  {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}

def skewSelector (A : Matrix O (Group R) ℤ) (s t : ℕ) (hk : 0 < k) :=
  selector (a:=Nat.clog 2 s) (m:=Fintype.card (Groups R))
    (layout (Groups R) (Groups R) K hk) s t (occupied A)

def skewCost (R K O : Type) [Fintype R] [Fintype K] [Fintype O] (s k c : ℕ) :=
  controlCost (Nat.clog 2 s) (panelCount R K k) k (Fintype.card (Groups R)) (rowBudget R O c)

omit [DecidableEq O] [DecidableEq K] in
theorem supported_counts (hc : Codes α C G H E) (hdist : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R))
    (hα : 0 < α) (hη : 0 < η) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : (((4*C+10)*(2*d) : ℕ) : ℝ) * 3 ≤ η*α*k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I)
    (S : Finset (Groups R)) (hne : S ≠ ∅) :
    Nat.clog 2 s + panelCount R K k + 4*k*Batch.cutoff (subrate α k) (Fintype.card I) + 2 ≤
      (occupied A S).card ∧ (occupied A S).card ≤ Fintype.card (Groups R) :=
  ⟨panel_room hc hdist hl hα hη hd hk he hs hr
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le) hne,
    card_le_univ _⟩

theorem skew_selector (hc : Codes α C G H E) (hdist : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R)) (h : Network A c)
    (hα : 0 < α) (hη : 0 < η) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : (((4*C+10)*(2*d) : ℕ) : ℝ) * 3 ≤ η*α*k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) :
    let t := Batch.cutoff (subrate α k) (Fintype.card I)
    let f := skewSelector (K:=K) A s t hk
    let l := skewCost R K O s k c
    Computes f l ∧ Alphabet (move (write f)) (9*l) l := by
  have hu := supported_counts hc hdist hl hα hη hd hk he hs hr
  have ho := indicators_network h
  exact ⟨compute_selector _ _ ho (fun S hS _ => hu S hS),
    selector_alphabet _ _ ho (fun S hS _ => hu S hS)⟩

end UnitaryQFT.Encoding.Sparse
