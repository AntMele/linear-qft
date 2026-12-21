import UnitaryQFT.Product.ModularSeed
import UnitaryQFT.Product.Flatten

/-! Applying the shift matrices from the port tables. Each row is
computed from the indicated subset of source coordinates directly,
including when different edges use the same source. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding
open scoped Classical
variable {M p s r g h b : ℕ} [NeZero M] {I K J C : Type}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {X : Type} [Reg X]

def A (p : ℕ) := 599*p+193
def S (p : ℕ) := 929*p+199
def N (p : ℕ) := 237*p+4

theorem at_proj (i : I) : Projection (fun x : W p I => x i) :=
  fun j => .inr ⟨(i,j),fun _ => rfl⟩

theorem pull_proj (e : J → I) : Projection (fun x : W p I => x ∘ e) :=
  fun j => .inr ⟨(e j.1,j.2),fun _ => rfl⟩

theorem add (hp : M+1 = 2^p) {x y : X → ZMod M}
    (hx : Computes (fun z => encode p (x z)) g)
    (hy : Computes (fun z => encode p (y z)) h) :
    Computes (fun z => encode p (x z+y z)) (g+h+A p) := by
  simpa only [decode_encode hp] using (hx.pair hy).seq (add_cost hp)

omit [Fintype I] in
theorem sum (hp : M+1 = 2^p) (T : Finset I) (f : X → I → ZMod M)
    (hf : ∀ i, Computes (fun x => encode p (f x i)) g) :
    Computes (fun x => encode p (∑ i ∈ T, f x i)) (T.card*(g+A p)) := by
  induction T using Finset.induction_on with
  | empty => simpa using Computes.proj (Projection.const (A:=X) (encode p (0:ZMod M)))
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,show T.card*(g+A p)+(g+A p) =
      g+T.card*(g+A p)+A p by omega]
    simpa only [sum_insert hi] using add hp (hf i) ih

theorem vector_add (hp : M+1 = 2^p) {x y : X → Grid M I}
    (hx : Computes (fun z => enc p (x z)) g)
    (hy : Computes (fun z => enc p (y z)) h) :
    Computes (fun z => enc p (x z+y z)) (g+h+Fintype.card I*A p) := by
  have hc : Computes (fun z : W p I × W p I => enc p (dec M z.1+dec M z.2))
      (Fintype.card I*A p) := by
    apply Computes.assemble
    intro i
    exact (add_cost hp).pre (projPair ((at_proj i).comp Projection.fst)
      ((at_proj i).comp Projection.snd))
  simpa only [dec_enc hp] using (hx.pair hy).seq hc

theorem vector_sub (hp : M+1 = 2^p) {x y : X → Grid M I}
    (hx : Computes (fun z => enc p (x z)) g)
    (hy : Computes (fun z => enc p (y z)) h) :
    Computes (fun z => enc p (x z-y z)) (g+h+Fintype.card I*S p) := by
  have hc : Computes (fun z : W p I × W p I => enc p (dec M z.1-dec M z.2))
      (Fintype.card I*S p) := by
    apply Computes.assemble
    intro i
    exact (sub_cost hp).pre (projPair ((at_proj i).comp Projection.fst)
      ((at_proj i).comp Projection.snd))
  simpa only [dec_enc hp] using (hx.pair hy).seq hc

omit [NeZero M] in
theorem normalize (hp : M+1 = 2^p) (I : Type) [Fintype I] [DecidableEq I] :
    Computes (fun z : W p I => enc p (dec M z)) (Fintype.card I*N p) :=
  Computes.assemble (fun i => (normalize_cost hp).pre (at_proj i))

def Apply (p : ℕ) (H : Matrix I K (ZMod M)) (g : ℕ) :=
  Computes (fun x : W p K => enc p (H *ᵥ dec M x)) g

theorem Apply.use (hp : M+1 = 2^p) {H : Matrix I K (ZMod M)} {x : X → Grid M K}
    (hH : Apply p H g) (hx : Computes (fun z => enc p (x z)) h) :
    Computes (fun z => enc p (H *ᵥ x z)) (h+g) := by
  unfold Apply at hH
  simpa only [dec_enc hp] using hx.seq hH

def term (p c : ℕ) := c*(N p+A p)+A p

theorem part_row [NeZero p] (hp : M+1 = 2^p) (G : Net p b I C)
    (i : Fin 5) (v : I × C) :
    Computes (fun x : W p (I × C) => encode p ((G.part i *ᵥ dec M x) v))
      (degree b i * term p (Fintype.card C)) := by
  simp only [G.shift_sum]
  unfold term
  have he : degree b i = (univ : Finset (Fin (degree b i))).card := by simp
  conv_rhs => rw [he]
  apply sum hp
  intro j
  by_cases hv : v.2 ∈ G.beta ⟨i,j⟩ v.1
  · simp only [hv,ite_true]
    refine (sum hp _ _ (g:=N p) ?_).mono
      (Nat.mul_le_mul_right _ (card_le_univ _))
    intro c
    exact (rotation_cost hp (G.shift ⟨i,j⟩ v.1)).pre (at_proj (G.src ⟨i,j⟩ v.1,c))
  · simp only [hv,ite_false]
    exact (Computes.proj (Projection.const _)).mono (Nat.zero_le _)

theorem part_apply [NeZero p] (hp : M+1 = 2^p) (G : Net p b I C) (i : Fin 5) :
    Apply p (G.part (M:=M) i)
      (Fintype.card (I × C)*(degree b i*term p (Fintype.card C))) :=
  Computes.assemble (part_row hp G i)

theorem small_apply [NeZero p] (hp : M+1 = 2^p) (G : Net p b I C) :
    Apply p (G.small (M:=M)) (Fintype.card (I × C)*(4*(b*term p (Fintype.card C)+A p))) := by
  apply Computes.assemble
  intro v
  have he (x : W p (Fin 4 × (I × C))) :
      (G.small *ᵥ dec M x) v = ∑ i : Fin 4,
        (G.part i.succ *ᵥ dec M (fun j => x (i,j))) v := by
    rw [mulVec,dotProduct,Fintype.sum_prod_type]
    rfl
  change Computes (fun x => encode p ((G.small *ᵥ dec M x) v)) _
  simp only [he]
  refine sum hp _ _ (g:=b*term p (Fintype.card C)) ?_
  intro i
  have hh := (part_row hp G i.succ v).pre (pull_proj (fun j => (i,j)))
  simpa only [degree,Fin.cases_succ] using hh

theorem small_transpose [NeZero p] (hp : M+1 = 2^p) (G : Net p b I C) :
    Apply p (G.small (M:=M))ᵀ (Fintype.card (Fin 4 × (I × C))*(b*term p (Fintype.card C))) := by
  apply Computes.assemble
  rintro ⟨i,v⟩
  have hh := part_row hp G.rev i.succ v
  rw [G.rev_part,degree,Fin.cases_succ] at hh
  exact hh

end UnitaryQFT.Product.Cyclic.Modular
