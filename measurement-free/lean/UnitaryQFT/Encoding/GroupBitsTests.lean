import UnitaryQFT.Encoding.GroupBitsWeight
import UnitaryQFT.Encoding.Compare
import UnitaryQFT.Encoding.SparseTerms

/-!
Physical tests on the four strings encoded by a panel. The occupied
positions are a separate input register. The bounds here cover testing
the string against this register, not computing the occupied positions.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset

namespace Computes

variable {X J : Type} [Reg X] [Fintype J] [DecidableEq J] {d g : ℕ}

theorem threshold (d t : ℕ) :
    Computes (fun x : Word d => decide (t ≤ x.val)) (282*d+289) := by
  rw [show 282*d+289 = 2*(141*d+144)+1 by omega]
  apply toggle (141*d+144)
  intro M _ _ _ p hp
  have hc := compare_projected (Projection.const (A:=M) (fun _ : Fin d => true)) hp t
  have he (x : Word d) : maskedWord (fun _ => true) x = x :=
    bit_ext fun i => by rw [at_word,at_word,maskedWord_bit]; simp
  simpa only [he] using hc.mono le_rfl (show 2*d+3 ≤ 141*d+144 by omega)

theorem atMost {f : X → J → Bool} (hf : Projection f) (t : ℕ)
    (hd : Fintype.card J < 2^d) :
    Computes (fun x => decide ((univ.filter fun i => f x i = true).card ≤ t))
      (Fintype.card J * addBudget d+(282*d+289)+5) := by
  have hp (i : J) : Projection (fun x => f x i) := fun j => hf (i,j)
  have hc := weightedCount (f:=f) (fun i => proj (hp i)) (1:Word d)
  rw [zero_add] at hc
  convert (hc.seq (threshold d (t+1))).negate using 1
  funext x
  have he : (univ.filter fun i => f x i = true).card < 2^d :=
    (card_le_univ _).trans_lt hd
  apply Bool.eq_iff_iff.mpr
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt he,Nat.lt_succ_iff]

theorem subset {f h : X → J → Bool} (hf : Projection f) (hh : Projection h) :
    Computes (fun x => decide (∀ i, f x i = true → h x i = true)) (Fintype.card J * 112) := by
  have hp (i : J) : Projection (fun x => f x i) := fun j => hf (i,j)
  have hq (i : J) : Projection (fun x => h x i) := fun j => hh (i,j)
  have hc := every (f:=fun x i => !(f x i && !(h x i)))
    (fun i => ((proj (hp i)).conjunction (proj (hq i)).negate).negate)
  convert hc using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [imp_iff_not_or]

end Computes

namespace Sparse

variable {X J R K : Type} [Reg X] [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a d : ℕ}

def paddingOK (e : J ↪ Fin n × Fin k) (x : Panel n k) : Bool :=
  decide (∀ z : Fin n × Fin k, z ∈ univ.map e ∨ x z.1 z.2 = false)

omit [DecidableEq J] in
theorem padding_computes (e : J ↪ Fin n × Fin k) :
    Computes (paddingOK e) (n*k*56) := by
  let f (x : Panel n k) (z : Fin n × Fin k) := if z ∈ univ.map e then false else x z.1 z.2
  have hp (z) : Projection (fun x => f x z) := by
    by_cases h : z ∈ univ.map e
    · simpa only [f,if_pos h] using Projection.const (A:=Panel n k) false
    · exact fun j => .inr ⟨(z.1,z.2,j),fun x => by simp only [f,if_neg h]; rfl⟩
  have hc := Computes.every (f:=fun x z => !(f x z)) (fun z => (Computes.proj (hp z)).negate)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  convert hc using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [paddingOK,decide_eq_true_eq]
  apply forall_congr'
  intro z
  by_cases h : z ∈ univ.map e
  · simp only [h,true_or,f,if_true];simp
  · simp only [h,false_or,f,if_false];simp

def columns (e : J ↪ Fin n × Fin k) (x : Panel n k) (i : J) := x (e i).1 (e i).2

theorem columns_proj (e : J ↪ Fin n × Fin k) : Projection (columns e) :=
  fun p => .inr ⟨((e p.1).1,(e p.1).2,p.2),fun _ => rfl⟩

def recover (e : J ↪ Fin n × Fin k) (x : Panel n k) :=
  univ.filter fun i => columns e x i = true

omit [DecidableEq J] in
theorem recover_pack (e : J ↪ Fin n × Fin k) (S : Finset J) :
    recover e (packPanel e S) = S := by
  ext i
  simp [recover,columns,packPanel]

omit [DecidableEq J] in
theorem padding_iff (e : J ↪ Fin n × Fin k) (x : Panel n k) :
    paddingOK e x = true ↔ packPanel e (recover e x) = x := by
  rw [paddingOK,decide_eq_true_eq]
  constructor
  · intro h
    funext i j
    by_cases he : (i,j) ∈ univ.map e
    · obtain ⟨z,_,hz⟩ := mem_map.mp he
      change packPanel e _ (i,j).1 (i,j).2 = x (i,j).1 (i,j).2
      rw [← hz]
      simp [recover,packPanel,columns]
    · have h' : (i,j) ∉ (recover e x).map e :=
        fun hx => he (map_subset_map.mpr (subset_univ _) hx)
      simpa [packPanel,h'] using ((h (i,j)).resolve_left he).symm
  · intro h z
    by_cases he : z ∈ univ.map e
    · exact .inl he
    · right
      have h' : z ∉ (recover e x).map e :=
        fun hx => he (map_subset_map.mpr (subset_univ _) hx)
      exact (congrFun (congrFun h z.1) z.2).symm.trans (by simp [packPanel,h'])

end Sparse
end UnitaryQFT.Encoding
