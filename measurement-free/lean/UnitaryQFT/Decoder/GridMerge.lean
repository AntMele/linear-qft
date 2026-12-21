import UnitaryQFT.Decoder.GridState

/-! Merging compact checks across scales. Each output coordinate is
a parity of selected child coordinates, since the maps from a child
are additive. Counting all wires gives a quadratic bound in the width
per child, sufficient for summability. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u v : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

abbrev Axis (u : ℕ) := Unit ⊕ Fin (8*u)

def bitAt (z : Rec u) : Axis u → Bool := Sum.elim (fun _ => z.1) z.2

def axis (j : Axis u) : Check u →+ ZMod 2 where
  toFun x := Sum.elim (fun _ => x.1) x.2 j
  map_zero' := by cases j <;> rfl
  map_add' _ _ := by cases j <;> rfl

def basis : Axis u → Check u
  | .inl _ => (1,0)
  | .inr i => (0,fun j => if i = j then 1 else 0)

def decodeRec (z : Rec u) : Check u :=
  ∑ j : Axis u, if bitAt z j then basis j else 0

theorem decode_bits (x : Check u) : decodeRec (Locate.bits x) = x := by
  have hh (a : ZMod 2) : (if Locate.toBit a then (1:ZMod 2) else 0) = a := by
    fin_cases a <;> rfl
  rw [decodeRec,Fintype.sum_sum_type]
  apply Prod.ext
  · simp [bitAt,Locate.bits,basis,Prod.fst_sum,apply_ite Prod.fst,hh]
  · funext i
    simp [bitAt,Locate.bits,basis,Prod.snd_sum,apply_ite Prod.snd,sum_apply,ite_apply,
      ← ite_and]
    rw [show (univ.filter fun k => Locate.toBit (x.2 k) = true ∧ k = i) =
        (if Locate.toBit (x.2 i) then {i} else ∅) by
          ext j; by_cases h : j = i <;> simp [h] <;> split <;> simp_all]
    have hx := hh (x.2 i)
    split <;> simp_all

theorem bitAt_proj (j : Axis u) : Projection (fun z : Rec u => bitAt z j) := by
  cases j with
  | inl l => exact Projection.fst
  | inr i => exact (Sort.get_proj i).comp Projection.snd

theorem axis_cost (a : Check u →+ ZMod 2) :
    Computes (fun z => Locate.toBit (a (decodeRec z))) ((1+8*u)*5) := by
  have aux (S : Finset (Axis u)) :
      Computes (fun z : Rec u => Locate.toBit
        (∑ j ∈ S, a (if bitAt z j then basis j else 0))) (S.card*5) := by
    induction S using Finset.induction_on with
    | empty => simpa using Computes.proj (Projection.const (A:=Rec u) (Locate.toBit 0))
    | @insert j S hj ih =>
      have hp : Projection (fun z : Rec u => Locate.toBit
          (a (if bitAt z j then basis j else 0))) := by
        cases hh : Locate.toBit (a (basis j))
        · convert Projection.const (A:=Rec u) false using 1
          funext z
          cases bitAt z j <;> simp [hh]
          rfl
        · convert bitAt_proj j using 1
          funext z
          cases bitAt z j <;> simp [hh]
          rfl
      simp only [sum_insert hj,Locate.bit_add,card_insert_of_notMem hj,Nat.succ_mul]
      simpa only [zero_add] using Sparse.bit_xor (Computes.proj hp) ih
  simpa only [decodeRec,map_sum,card_univ,Axis,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin] using aux univ

def mergeOne (D : P.Refinement) (u : ℕ) (j : Place P (u+2))
    (z : Banks P (u+1)) : Check (u+2) :=
  ∑ i ∈ D.children u j.1 (center P (u+2) j), D.lift u j.1 (center P (u+2) j) i
    (decodeRec (z (home P (u+1) j.1 i)))

def merge (D : P.Refinement) (u : ℕ) (z : Banks P (u+1)) : Banks P (u+2) :=
  fun j => Locate.bits (mergeOne D u j z)

theorem merge_eq (D : P.Refinement) (u : ℕ) (E : Finset I) :
    merge D u (state P (u+1) (P.checks E (u+1))) =
      state P (u+2) (P.checks E (u+2)) := by
  funext j
  change Locate.bits _ = Locate.bits (P.checks E (u+2) j.1 (center P (u+2) j))
  rw [← D.merge_eq,Refinement.merge]
  simp only [mergeOne,state_eq,decode_bits,D.merge_eq]

omit [Fintype I] in
theorem child_count (D : P.Refinement) (u : ℕ)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) (c : Color) (i : I) :
    (D.children u c i).card ≤ 256 := by
  have hh := P.size (u+2) c i
  rw [← D.cover,card_biUnion (D.disjoint u c i)] at hh
  simp only [hs,sum_const,smul_eq_mul] at hh
  rw [show 8*(u+2) = 8+8*(u+1) by omega,pow_add] at hh
  exact Nat.le_of_mul_le_mul_right hh (by positivity)


theorem parent_count (D : P.Refinement) (u : ℕ) :
    Fintype.card (Place P (u+2)) ≤ Fintype.card (Place P (u+1)) := by
  let f (z : Place P (u+1)) := home P (u+2) z.1 (center P (u+1) z)
  apply Fintype.card_le_of_surjective f
  rintro ⟨c,k⟩
  obtain ⟨i,_,hk⟩ := mem_image.mp k.property
  let j := home P (u+1) c i
  have hh : P.bucket (u+1) c (center P (u+1) j) = P.bucket (u+1) c i :=
    center_eq P (u+1) j
  have hi := P.mem (u+1) c (center P (u+1) j)
  rw [hh] at hi
  have hm := P.nested D (by omega : 1 ≤ u+1) (by omega : u+1 ≤ u+2) c i hi
  refine ⟨j,congrArg (Sigma.mk c) (Subtype.ext ?_)⟩
  exact (P.same _ _ _ _ hm).trans hk

theorem merge_axis (D : P.Refinement) (u : ℕ)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1)))
    (j : Place P (u+2)) (b : Axis (u+2)) :
    Computes (fun z => Locate.toBit (axis b (mergeOne D u j z)))
      (256*((1+8*(u+1))*5+5)) := by
  let m := center P (u+2) j
  let a (i : I) := (axis b).comp (D.lift u j.1 m i)
  have aux (S : Finset I) : Computes (fun z : Banks P (u+1) => Locate.toBit
      (∑ i ∈ S, a i (decodeRec (z (home P (u+1) j.1 i)))))
      (S.card*((1+8*(u+1))*5+5)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Computes.proj (Projection.const (A:=Banks P (u+1)) (Locate.toBit 0))
    | @insert i S hi ih =>
      have he := (axis_cost (a i)).pre (Sort.get_proj (home P (u+1) j.1 i))
      simp only [sum_insert hi,Locate.bit_add,card_insert_of_notMem hi,Nat.succ_mul S.card]
      exact (Sparse.bit_xor he ih).mono (by omega)
  simp only [mergeOne,map_sum]
  exact (aux _).mono (Nat.mul_le_mul_right _ (child_count D u hs _ _))

theorem merge_cost (D : P.Refinement) (u : ℕ)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1))) :
    Computes (merge D u) (1000000 * price I (u+1)) := by
  have hp : Projection (fun z : Axis (u+2) → Bool =>
      (z (.inl ()),fun l : Fin (8*(u+2)) => z (.inr l))) := by
    rintro (b|⟨l,b⟩)
    · exact .inr ⟨(.inl (),b),fun _ => rfl⟩
    · exact .inr ⟨(.inr l,b),fun _ => rfl⟩
  have hc := Computes.assemble (f:=merge D u) (fun j =>
    (Computes.assemble (f:=fun z l => Locate.toBit (axis l (mergeOne D u j z)))
      (merge_axis D u hs j)).map hp)
  apply hc.mono
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  calc
    _ ≤ 9 * rows I (u+1) * ((1+8*(u+2)) * (256*((1+8*(u+1))*5+5))) :=
      Nat.mul_le_mul_right _ ((parent_count D u).trans (place_count hs))
    _ ≤ _ := by
      have h₁ : 1+8*(u+2) ≤ 2*(1+8*(u+1)) := by omega
      have h₂ : (1+8*(u+1))*5+5 ≤ (1+8*(u+1))*10 := by omega
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₂))).trans ?_
      unfold price
      rw [show 9*rows I (u+1) * (2*(1+8*(u+1)) * (256*((1+8*(u+1))*10))) =
        46080 * (rows I (u+1)*(1+8*(u+1))^2) by ring]
      gcongr <;> omega
end UnitaryQFT.Voting.Grid
