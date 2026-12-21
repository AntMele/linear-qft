import UnitaryQFT.Wired.Sequence
import UnitaryQFT.Encoding.Physical

/-! Print one copy of a diagonal circuit per requested argument. Different arguments can share input wires. Only the work registers have to be disjoint. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Batch
set_option synthInstance.maxSize 1024
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  {b g k s : ℕ}

def productList (k : ℕ) (e : Pos B ≃ Fin b) (r : Fin k → Read A B) (c : Circuit B) :
    Circuit A :=
  pool (0+c.aux+0+b) k (fun i => pullList e (r i) c) (fun _ => le_rfl)

theorem productList_size {c : Circuit B} (h : Size c g) (e : Pos B ≃ Fin b)
    (r : Fin k → Read A B) : Size (productList k e r c) (k*(g+49*b)) :=
  pool_size _ (fun i => pullList_size h e (r i)) (by have := h.space;omega)

theorem productList_has [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {c : Circuit B} {u : B → ℂ} {r : Fin k → Read A B} {z : Fin k → A → B}
    (h : Has c (diagonal u)) (e : Pos B ≃ Fin b) (hr : ∀ i, Reads (r i) (z i)) :
    Has (productList k e r c) (diagonal fun x => ∏ i, u (z i x)) :=
  pool_diagonal (u:=fun i x => u (z i x)) _ (fun i => pullList_diag h e (hr i))

def cell (s : ℕ) (i : I) : Read (Input I s) (Shift s)
  | .inl j => .inr (.inl (i,j))
  | .inr j => .inr (.inr (i,j))

theorem cell_reads (i : I) :
    Reads (cell s i) (fun x => (x.1 i,x.2 i)) := by rintro x (j|j) <;> rfl

def layer (e : Fin k ≃ I) (c : Circuit (Shift s)) : Circuit (Input I s) :=
  productList k (bothOrder s) (fun i => cell s (e i)) c

theorem layer_size {c : Circuit (Shift s)} (h : Size c g) (e : Fin k ≃ I) :
    Size (layer e c) (k*(g+98*s)) := by
  rw [show 98*s = 49*(s+s) by omega]
  exact productList_size h (bothOrder s) (fun i => cell s (e i))

theorem layer_has {c : Circuit (Shift s)} {f : Shift s → ℂ}
    (h : Has c (diagonal f)) (e : Fin k ≃ I) :
    Has (layer e c) (diagonal (Encoding.productOn f)) := by
  convert productList_has h (bothOrder s) (fun i => cell_reads (e i)) using 1
  congr 1
  funext x
  exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {l m : ℕ}

def layers (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K) (c : Circuit (Shift s)) :
    Circuit (Encoding.Outputs I J K s) :=
  seq (right (layer w c) _)
    (left (seq (right (layer v c) _) (left (layer e c) _)) _)

theorem layers_size {c : Circuit (Shift s)} (h : Size c g)
    (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K) :
    Size (layers e v w c) ((k+l+m)*(g+98*s)) := by
  have he := ((layer_size h w).right (Input I s × Input J s)).seq
    ((((layer_size h v).right (Input I s)).seq ((layer_size h e).left (Input J s))).left
      (Input K s))
  exact he.mono (by ring_nf; exact le_rfl)

theorem layers_has {c : Circuit (Shift s)} {f : Shift s → ℂ}
    (h : Has c (diagonal f)) (e : Fin k ≃ I) (v : Fin l ≃ J) (w : Fin m ≃ K) :
    Has (layers e v w c) (diagonal (Encoding.localProduct f)) := by
  have hv := ((layer_has h v).rightD (Input I s)).seq ((layer_has h e).leftD (Input J s))
  rw [diagonal_mul_diagonal] at hv
  have he := ((layer_has h w).rightD (Input I s × Input J s)).seq (hv.leftD (Input K s))
  rw [diagonal_mul_diagonal] at he
  exact he

end UnitaryQFT.Preprocessing.Wired
