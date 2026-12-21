import UnitaryQFT.Encoder.Reader

/-! The 1024 outgoing ports of each vertex give the sparse layer. The corresponding matrix has the expansion property used in the distance proof. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

def edgeNet {n m : ℕ} (a : Fin n → Fin 1024 → Fin m) : Net (Fin n) (Fin m) :=
  Net.edges ((Index.fin n).prod (Index.fin 1024)) Prod.fst (fun z => a z.1 z.2)

/-- Store the destinations once before printing either direction. -/
@[noinline] def fill {n m : ℕ} (a : Fin n → Fin 1024 → Fin m) :=
  Vector.ofFn fun i => Vector.ofFn (a i)

def compressorNet (r : Reader) (p : ℕ) :=
  let v := fill (neighbor r p)
  edgeNet (fun i j => v[i][j])

theorem fill_eq (r : Reader) (p : ℕ) :
    compressorNet r p = edgeNet (neighbor r p) := by
  unfold compressorNet
  apply congrArg edgeNet
  funext i j
  simp [fill]

theorem graph_ports (K : Seed) (p : ℕ) :
    Net.Incidence (fun z : Fin (count p K.r) × Fin 1024 => z.1)
      (fun z => K.address ((leftIndex p K.r).symm z.1) z.2) (incidence (K.graph p)) := by
  intro j i
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp only [incidence,Matrix.of_apply,Expanders.Seed.graph,and_true]
    by_cases hj : j ∈ univ.image (K.address ((leftIndex p K.r).symm i))
    · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
      rw [if_pos hj,sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        have hn : j ≠ K.address ((leftIndex p K.r).symm i) l :=
          fun e => hl ((K.sorted _).injective (e.symm.trans hk.symm))
        simp [hn]
      · simp
    · have h : ∀ l, j ≠ K.address ((leftIndex p K.r).symm i) l := by
        intro l e
        exact hj (Finset.mem_image.mpr ⟨l,mem_univ _,e.symm⟩)
      simp [hj,h]
  · intro l _ hl
    simp [Ne.symm hl]
  · exact fun h => False.elim (h (mem_univ i))

theorem port_matrix (K : Seed) (p : ℕ) {n m : ℕ} (hn : n = count p K.r)
    (hm : m = rows p K.r) (a : Fin n → Fin 1024 → Fin m)
    (ha : ∀ i k, Fin.cast hm (a i k) =
      K.address ((leftIndex p K.r).symm (Fin.cast hn i)) k) :
    ∃ C : Matrix (Fin m) (Fin n) ℤ, (edgeNet a).Prints C (1024*n) ∧
      ∀ x, (wt x : ℝ) ≤ μ * n → 4 * wt x ≤ wt (C *ᵥ x) := by
  subst n m
  have he : a = fun i => K.address ((leftIndex p K.r).symm i) := by
    funext i k
    exact ha i k
  subst a
  refine ⟨incidence (K.graph p),?_,incidence_amplifies (K.regular _) (K.expands _)⟩
  have hc := incidence_size (K.regular p)
  rw [Nat.mul_comm] at hc ⊢
  exact (graph_ports K p).prints _ hc

theorem compressor_prints (K : Seed) (p : ℕ) :
    let n := width (standard K) (p+1)
    ∃ C : Matrix (Fin (width (standard K) p)) (Fin n) ℤ,
      (compressorNet (standard K) p).Prints C (1024*n) ∧
      ∀ x, (wt x : ℝ) ≤ μ * n → 4 * wt x ≤ wt (C *ᵥ x) := by
  dsimp only
  rw [fill_eq]
  exact port_matrix K (p+1) (width_eq K (p+1)) (rows_eq K p) _ (neighbor_eq K p)

end Encoder

end UnitaryQFT.Preprocessing.Wired
