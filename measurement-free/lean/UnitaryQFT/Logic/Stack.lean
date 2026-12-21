import UnitaryQFT.Logic.NetworkList

/-! Stacking two encoders concatenates their outputs. The transpose runs the two transposes on separate inputs, then adds their outputs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Batch Encoding
set_option synthInstance.maxSize 2048

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {s a b : ℕ}

namespace Net

def part (s : ℕ) (e : Index J) (v : J → I) : Plan (V I s) (V J s) :=
  Plan.fromRead (e.bits s) (fun j => .inr (v j.1,j.2))

theorem part_has (s : ℕ) (e : Index J) (v : J → I) :
    (part s e v).Computes (fun x => x ∘ v) :=
  Plan.read_has (reads_remap v (Word s)) _

theorem part_cost (s : ℕ) (e : Index J) (v : J → I) :
    (part s e v).Cost (6*(e.count*s)) := Plan.read_cost _ _

def glue (s : ℕ) (v : Index J) (w : Index K) : Plan (V J s × V K s) (V (J ⊕ K) s) :=
  Plan.fromRead ((v.sum w).bits s) (fun i => Sum.elim (fun l => .inr (.inl (l,i.2)))
    (fun l => .inr (.inr (l,i.2))) i.1)

theorem glue_has (s : ℕ) (v : Index J) (w : Index K) :
    (glue s v w).Computes (fun z => Sum.elim z.1 z.2) :=
  Plan.read_has (reads_glue J K (Word s)) _

theorem glue_cost (s : ℕ) (v : Index J) (w : Index K) :
    (glue s v w).Cost (6*((v.count+w.count)*s)) := Plan.read_cost _ _

def split (e : Index I) (v : Index J) (w : Index K) (c : Net I J) (t : Net I K) :
    Net I (J ⊕ K) where
  go s := ((c.go s).pair (t.go s)).chain (joinOrder (v.bits s) (w.bits s)) (glue s v w)
  back s :=
    (((part s v Sum.inl).chain (v.bits s) (c.back s)).pair
      ((part s w Sum.inr).chain (w.bits s) (t.back s))).chain
        (joinOrder (e.bits s) (e.bits s)) (arrayPlus s e)

variable {A : Matrix J I ℤ} {B : Matrix K I ℤ} {c : Net I J} {t : Net I K}

theorem Prints.split (hc : c.Prints A a) (ht : t.Prints B b)
    (e : Index I) (v : Index J) (w : Index K) :
    (c.split e v w t).Prints (stack A B) (a+b+3*e.count+v.count+w.count) := by
  refine ⟨(hc.arithmetic.pair ht.arithmetic).mono (by rw [e.card];omega),?_,?_,?_,?_⟩
  · intro s
    have he : applyWords (s:=s) (stack A B) =
        fun x => Sum.elim (applyWords A x) (applyWords B x) := by
      funext x j
      cases j <;> rfl
    rw [he]
    exact ((hc.direct s).pair (ht.direct s)).chain (glue_has s v w) _
  · intro s
    have he : applyWords (s:=s) (stack A B)ᵀ =
        fun x => applyWords Aᵀ (x ∘ Sum.inl) + applyWords Bᵀ (x ∘ Sum.inr) := by
      funext x
      simpa only [transpose_transpose] using apply_merge Aᵀ Bᵀ x
    rw [he]
    exact (((part_has s v Sum.inl).chain (hc.transpose s) _).pair
      ((part_has s w Sum.inr).chain (ht.transpose s) _)).chain (plus_has s e) _
  · intro s
    apply (((hc.first s).pair (ht.first s)).chain (glue_cost s v w)
      (joinOrder (v.bits s) (w.bits s))).mono
    simp only [fee,Nat.add_mul,Nat.mul_add,Nat.mul_one,mul_left_comm _ 133,mul_assoc]
    omega
  · intro s
    apply ((((part_cost s v (Sum.inl : J → J ⊕ K)).chain (hc.second s) (v.bits s)).pair
      ((part_cost s w (Sum.inr : K → J ⊕ K)).chain (ht.second s) (w.bits s))).chain
        (plus_cost s e) (joinOrder (e.bits s) (e.bits s))).mono
    simp only [fee,Nat.add_mul,Nat.mul_add,Nat.mul_one,mul_left_comm _ 133,mul_assoc]
    omega

end Net

end UnitaryQFT.Preprocessing.Wired
