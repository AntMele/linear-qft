import UnitaryQFT.Pivots.Fixed

/-! Choose one fixed group width. For every input length the corresponding cutoff is an integer division, so the generator never has to store a real rate. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}


structure Choice (r : Reader) (α η : ℝ) where
  group : ℕ
  positive : 1 ≤ group
  low : 1 / (group:ℝ)^2 ≤ α
  enough : (((4*totalCap r+10)*slots r : ℕ) : ℝ)*3 ≤ η*α*group

theorem choose (r : Reader) (hα : 0 < α) (hη : 0 < η) : Nonempty (Choice r α η) := by
  let c : ℝ := ((4*totalCap r+10)*slots r : ℕ)*3
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1/α) (c/(η*α)))
  obtain ⟨h,g⟩ := max_lt_iff.mp hk
  have hp : (0:ℝ) < k := lt_trans (by positivity) h
  have hp' : 1 ≤ k := by exact_mod_cast hp
  refine ⟨⟨k,hp',?_,?_⟩⟩
  · have hl := (div_lt_iff₀ hα).mp h
    have hu : (1:ℝ) ≤ k := by exact_mod_cast hp'
    apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)^2)).mpr
    exact hl.le.trans (by rw [mul_comm _ α]; gcongr; nlinarith)
  · rw [mul_comm (η*α)]
    exact ((div_lt_iff₀ (by positivity)).mp g).le

noncomputable def density (k : ℕ) : ℝ := 1/(k:ℝ)^2

def limit (k n : ℕ) := n / (k^2)

theorem limit_eq (k n : ℕ) :
    limit k n = Batch.cutoff (density k) n := by
  unfold limit Batch.cutoff density
  rw [div_mul_eq_mul_div,one_mul,←Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast]

def extraOrder (r : Reader) (n : ℕ) : Index (Extra r n) := Index.fin _

def cells (r : Reader) (n : ℕ) :=
  Code.cellIndex (rowsOf r n) (rowsOf r n) (extraOrder r n)

def panels (r : Reader) (n k : ℕ) := ((cells r n).count+k-1)/k

theorem capacity (r : Reader) (n : ℕ) (hk : 0 < k) : (cells r n).count ≤ panels r n k*k :=
  ceilGroups_ge _ hk

theorem panels_eq (r : Reader) (n k : ℕ) :
    panels r n k = panelCount (Rows r n) (Extra r n) k := by
  unfold panels panelCount ceilGroups cells Sparse.length
  have hc : Fintype.card (Groups (Rows r n)) = (rowsOf r n).count := (rowsOf r n).card
  rw [Code.cellSize,hc,(extraOrder r n).card]

def gatherCells (r : Reader) (n : ℕ) (hk : 0 < k) :=
  Code.layoutOf (cells r n) (capacity r n hk)

end Pivots

end UnitaryQFT.Preprocessing.Wired
