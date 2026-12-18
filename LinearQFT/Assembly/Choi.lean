import LinearQFT.Assembly.Parallel
import LinearQFT.Circuit.Choi

/-!
The preparation loop of Figure 3 enumerates p rows of w possible
distances. It does not scan all p² pairs to select the retained phases.
-/

namespace LinearQFT.Assembly
open Circuit Resource Factory Matrix Finset

variable {S : Set Wire} {P p w i j : ℕ}

def candidates (p w : ℕ) : List (ℕ × ℕ) :=
  ((List.range p) ×ˢ (List.range w)).filter (fun z => z.1+z.2 < p)

def phases (p w : ℕ) : List (ℕ × ℕ) :=
  (candidates p w).map fun z => (z.1,p-1-(z.1+z.2))

theorem mem_candidates (p w i j : ℕ) :
    (i,j) ∈ candidates p w ↔ i < p ∧ j < w ∧ i+j < p := by
  simp [candidates,and_assoc]

theorem phases_nodup (p w : ℕ) : (phases p w).Nodup := by
  apply List.Nodup.map_on _ (List.Nodup.filter _ (List.nodup_range.product List.nodup_range))
  rintro ⟨i,j⟩ h ⟨a,b⟩ k he
  simp at h k
  simp only [Prod.mk.injEq] at he ⊢
  omega

theorem phases_exact (p w : ℕ) : (phases p w).toFinset = kept p w := by
  ext ⟨i,j⟩
  simp only [List.mem_toFinset,phases,List.mem_map,kept,grid,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩
    rw [mem_candidates] at h
    simp only [Prod.mk.injEq] at he
    omega
  · intro h
    refine ⟨(i,p-1-(i+j)),(mem_candidates ..).mpr (by omega),?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

theorem phases_length (p w : ℕ) : (phases p w).length ≤ p*w := by
  rw [← List.toFinset_card_of_nodup (phases_nodup p w), phases_exact]
  exact kept_card _ _

def phasePair (p : ℕ) (x y : Span) (z : ℕ × ℕ) : Tape :=
  cp (x.get z.1) (y.get z.2) ((2 : Word p)^(z.1+z.2))

def bandTape (x y : Span) (p w : ℕ) : Tape :=
  (phases p w).flatMap (phasePair p x y)

def rawTape (x y : Span) (p w : ℕ) := spread x p ++ spread y p ++ bandTape x y p w

def freshTape (x y : Span) (w : ℕ) (z : Pair p) := rawTape x y p w ++ randomizeTape x y z

theorem phasePair_correct (x y : Span) (hi : i < p) (hj : j < p) :
    Diag S (words x y p) (fun z => χ (weight z.1 z.2 (i,j) : Word p)) (phasePair p x y (i,j)) := by
  have hc := cp_at (S := S) (words x y p) (Sum.inl (⟨i,hi⟩ : Fin p))
    (Sum.inr (⟨j,hj⟩ : Fin p)) (by simp) ((2 : Word p)^(i+j))
  exact hc.change (fun z => (weight_factor z.1 z.2 i j).symm)

theorem band_correct (x y : Span) (p w : ℕ) :
    Diag S (words x y p) (fun z => χ (band w z.1 z.2 : Word p)) (bandTape x y p w) := by
  have hc (z : ℕ × ℕ) (hz : z ∈ phases p w) :
      Diag S (words x y p) (fun r => χ (weight r.1 r.2 z : Word p)) (phasePair p x y z) := by
    rw [← List.mem_toFinset, phases_exact] at hz
    simp only [kept,grid,mem_filter,mem_product,mem_range] at hz
    exact phasePair_correct _ _ hz.1.1 hz.1.2
  apply (Diag.prod (phases p w)
    (fun z (r : Pair p) => χ (weight r.1 r.2 z : Word p)) _ hc).change
  intro r
  rw [← List.prod_toFinset _ (phases_nodup _ _),phases_exact]
  simp only [band, Nat.cast_sum, χ_sum]

theorem raw_correct (x y : Span) (p w : ℕ) :
    Prepare S (words x y p) (raw p w) (rawTape x y p w) := by
  have hc := ((spread_correct (S := S) x p).both (spread_correct y p)).next
    (band_correct x y p w).emit
  have he : diagonal (fun z : Pair p => χ (band w z.1 z.2 : Word p)) *ᵥ
      pairKet (plus p) (plus p) = raw p w := by
    funext z
    rw [diag_vec]
    simp only [plus, pairKet, raw, sc_mul, invM, mul_comm]
  rw [he] at hc
  exact hc

theorem choi_correct (x y : Span) (p : ℕ) :
    Prepare S (words x y p) (choi p) (rawTape x y p p) := by
  simpa only [raw_perfect (le_refl p)] using raw_correct (S := S) x y p p

theorem fresh_correct (h : Arithmetic S p) (x y : Span) (w : ℕ) (z : Pair p) :
    Prepare S (words x y p) (randomCopy p w z) (freshTape x y w z) :=
  (raw_correct x y p w).next (randomize_correct h x y z)

theorem band_budget (x y : Span) (hp : p+1 ≤ P) (w : ℕ) : Budget P (5*(p*w)) (bandTape x y p w) := by
  have H (z : ℕ × ℕ) (_ : z ∈ phases p w) : Budget P 5 (phasePair p x y z) :=
    ⟨le_rfl,cp_precision _ _ _ hp⟩
  exact (Budget.loop H).enlarge (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (phases_length p w))

theorem raw_budget (x y : Span) (hp : p+1 ≤ P) (w : ℕ) :
    Budget P ((5*w+2)*p) (rawTape x y p w) :=
  (((spread_budget x p).append (spread_budget y p)).append (band_budget x y hp w)).enlarge
    (by nlinarith)

theorem fresh_budget (x y : Span) (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (w : ℕ)
    (z : Pair p) : Budget P ((5*w+96)*p) (freshTape x y w z) :=
  ((raw_budget x y hp w).append (randomize_budget _ _ z (by omega) h3)).enlarge (by nlinarith)

end LinearQFT.Assembly
