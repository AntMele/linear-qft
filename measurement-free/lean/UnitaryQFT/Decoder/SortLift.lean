import UnitaryQFT.Decoder.SortDrop
import UnitaryQFT.Decoder.GridMerge

/-! Appendix F. Widen each child count before summing it into its
parent. For the locator we can reuse the parity and locator circuit,
since an address offset is added precisely for odd child counts. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

variable {v : ℕ}

def liftCount (u : ℕ) (f : Place P v → Finset I) (z : Table P u)
    (j : Place P v) : Word (8*v+1) :=
  ∑ i ∈ f j, (Nat.cast (z (home P u j.1 i)).1.val : Word (8*v+1))

theorem liftCount_eq (f : Place P v → Finset I)
    (hc : ∀ j, (f j).biUnion (P.bucket u j.1) = j.2.val)
    (hd : ∀ j, Set.PairwiseDisjoint (↑(f j) : Set I) (P.bucket u j.1)) (E : Finset I) (j : Place P v) :
    liftCount u f (counts P u E) j = (counts P v E j).1 := by
  let S := f j
  have he : E ∩ j.2.val = S.biUnion (fun i => E ∩ P.bucket u j.1 i) := by
    rw [← inter_biUnion,hc]
  have hd : Set.PairwiseDisjoint (↑S : Set I) (fun i => E ∩ P.bucket u j.1 i) :=
    fun _ hi _ hk hik => (hd j hi hk hik).mono
      inter_subset_right inter_subset_right
  conv => rhs; rw [← ZMod.natCast_zmod_val (counts P v E j).1,
    (counts_exact P v E j).1,he,card_biUnion hd,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(counts_exact P u E _).1]
  rfl

def liftTable (f : Place P v → Finset I) (m : Banks P u → Banks P v) (z : Table P u) : Table P v :=
  let loc := m (fun k => parity (z k))
  fun j => (liftCount u f z j,unpack (loc j).2)

theorem liftTable_eq (f : Place P v → Finset I) (m : Banks P u → Banks P v)
    (hc : ∀ j, (f j).biUnion (P.bucket u j.1) = j.2.val)
    (hd : ∀ j, Set.PairwiseDisjoint (↑(f j) : Set I) (P.bucket u j.1))
    (hm : ∀ E, m (state P u (P.checks E u)) = state P v (P.checks E v)) (E : Finset I) :
    liftTable f m (counts P u E) = counts P v E := by
  funext j
  have he := funext (parity_counts P u E)
  simp only [liftTable,liftCount_eq f hc hd,he,hm]
  rw [← parity_counts,parity,unpack_packed]

theorem liftCount_cost (f : Place P v → Finset I)
    (hc : ∀ j, (f j).card ≤ 256) (hpa : Fintype.card (Place P v) ≤ Fintype.card (Place P u))
    (hu : 1 ≤ u) (hv : v = u+1)
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (liftCount u f) (900000 * price I u) := by
  let T := Table P u
  let W := Word (8*v+1)
  let read (j : Place P v) (i : I) (z : T) : W := (Nat.cast (z (home P u j.1 i)).1.val : Word (8*v+1))
  have hp (j : Place P v) (i : I) : Projection (read j i) :=
    (Projection.widen _ _).comp (Projection.fst.comp (Sort.get_proj _))
  have aux (j : Place P v) (S : Finset I) :
      Computes (fun z => ∑ i ∈ S, read j i z) (S.card*addBudget (8*v+1)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Computes.proj (Projection.const (A:=T) (0:W))
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,Nat.succ_mul S.card]
      simp only [sum_insert hi]
      exact (((Computes.proj (hp j i)).pair ih).seq
        (sum_words Projection.fst Projection.snd)).mono (by omega)
  have hc := Computes.assemble (f:=liftCount u f) (fun j =>
    (aux j _).mono (Nat.mul_le_mul_right _ (hc j)))
  apply hc.mono
  have ha := hpa.trans (place_count hs)
  have hh : addBudget (8*v+1) ≤ 370*(1+8*u)^3 := by
    have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
    unfold addBudget
    omega
  have ht := Nat.mul_le_mul ha (Nat.mul_le_mul_left 256 hh)
  rw [show 9*rows I u * (256*(370*(1+8*u)^3)) =
    852480 * price I u by unfold price;ring] at ht
  omega

theorem liftTable_cost (f : Place P v → Finset I) (m : Banks P u → Banks P v)
    (hc : ∀ j, (f j).card ≤ 256) (hpa : Fintype.card (Place P v) ≤ Fintype.card (Place P u))
    (hu : 1 ≤ u) (hv : v = u+1)
    (hmrg : Computes m (1000000 * price I u))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (liftTable f m) (1900000 * price I u) := by
  have hp : Projection (fun z : Table P u => fun j => parity (z j)) :=
    fun p => ((parity_proj _).comp (Sort.get_proj p.1)) p.2
  let T := (Place P v → Word (8*v+1)) × Banks P v
  have hm : Projection (fun z : T => fun j => (z.1 j,unpack (z.2 j).2)) := by
    rintro ⟨j,b⟩
    exact (projPair ((Sort.get_proj j).comp Projection.fst)
      ((unpack_proj _).comp (Projection.snd.comp ((Sort.get_proj j).comp Projection.snd)))) b
  exact (((liftCount_cost f hc hpa hu hv hs).pair (hmrg.pre hp)).map hm).mono (by omega)

def children (D : P.Refinement) (u : ℕ) (j : Place P (u+2)) :=
  D.children u j.1 (center P (u+2) j)

def stepDrop (D : P.Refinement) (u : ℕ) (z : Table P (u+1)) :
    Banks P (u+1) × Table P (u+2) :=
  let v := drop P (u+1) z
  (v.1,liftTable (children D u) (merge D u) v.2)

theorem stepDrop_eq (D : P.Refinement) (u : ℕ) (S : Finset I)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) :
    stepDrop D u (counts P (u+1) S) =
      (record P (u+1) (P.store (u+1) (S \ P.leftOver (u+1) S)
        (fun i => least (P.isolated (u+1) S i))),
        counts P (u+2) (P.leftOver (u+1) S)) := by
  have he : ∀ j, (children D u j).biUnion (P.bucket (u+1) j.1) = j.2.val :=
    fun j => (D.cover u j.1 _).trans (center_eq P (u+2) j)
  simp only [stepDrop,drop_eq P (u+1) S hs,liftTable_eq (children D u) (merge D u) he
    (fun j => D.disjoint u j.1 _) (merge_eq D u)]

theorem stepDrop_cost (D : P.Refinement) (u : ℕ)
    (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P (u+1) h))
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) :
    Computes (stepDrop D u) (13000000 * price I (u+1)) := by
  exact ((drop_cost hg hs).seq ((Computes.proj Projection.fst).pair
    ((liftTable_cost (children D u) (merge D u) (fun j => child_count D u hs j.1 _)
      (parent_count D u) (by omega) rfl (merge_cost D u hs) hs).pre Projection.snd))).mono (by omega)

end UnitaryQFT.Voting.Grid
