import HexagonV2.Lookup.Exists

/-!
# Splitting the addresses and the table

High bits select the block and low bits select the offset. Both
splittings are projections onto distinct input wires. Extra request
slots are filled with blanks.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- The block number is the high part of a binary address. -/
def splitAddress (q d : ℕ) :
    Cell (Word (q+d) × Bool) ≃ Cell (Word q × Probe d) :=
  (Equiv.refl Bool).prodCongr
    (((joinEquiv q d).symm.prodCongr (Equiv.refl Bool)).trans (Equiv.prodAssoc _ _ _))

theorem splitAddress_layout (q d : ℕ) : Wiring (splitAddress q d) :=
  (Wiring.refl Bool).prod ((((Wiring.join q d).symm).prod (Wiring.refl Bool)).trans
    (Wiring.assoc _ _ _))

def readdress (q d m : ℕ) (x : Queries n (q+d)) : Jobs q d m :=
  Scan.padded fun i => splitAddress q d (x i)

theorem readdress_cost (h : Shape q d m u) (n : ℕ) :
    Cost (volume m d u) (u+1) 10 (readdress (n:=n) q d m) := by
  have he := (Scan.pad_pick (Cell (Word q × Probe d)) n m).compute.input
    (Wiring.array (I:=Fin n) (splitAddress_layout q d))
  apply Cost.of_comp he
  · exact Nat.mul_le_mul_left _ (h.jobs.trans_eq (one_mul _))
  · omega

def blockPosition (q d : ℕ) : Fin (2^q) × Fin (2^d) ≃ Fin (2^(q+d)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 q d).symm)

theorem position_val (i : Fin (2^q)) (j : Fin (2^d)) :
    (blockPosition q d (i,j)).val = i.val * 2^d + j.val := by
  change (finProdFinEquiv (i,j)).val = _
  rw [finProdFinEquiv_apply_val]
  dsimp; ring

def partition (q d : ℕ) (y : Word (2^(q+d))) : Segments q d :=
  fun i => Reg.enc.symm fun j => bit y (blockPosition q d (i,j)).val

theorem partition_pick (q d : ℕ) : Pick (partition q d) := by
  refine ⟨⟨fun z => Sum.inl (blockPosition q d z),
    fun _ _ h => (blockPosition q d).injective (Sum.inl.inj h)⟩,?_⟩
  rintro y ⟨i,j⟩
  change atBit (partition q d y i) j = bit y (blockPosition q d (i,j)).val
  simp [partition,atBit]

theorem partition_bit (y : Word (2^(q+d))) (i : Word q) (j : Word d) :
    bit (partition q d y (address i)) j.val = bit y (joinWord i j).val := by
  change Reg.enc (partition q d y (address i)) (address j) = _
  simp [partition,position_val,address]

theorem split_bit (y : Word (2^(q+d))) (v : Cell (Word (q+d) × Bool)) :
    let w := splitAddress q d v
    bit (partition q d y (address w.2.1)) w.2.2.1.val = bit y v.2.1.val := by
  obtain ⟨b,t,s⟩ := v
  obtain ⟨⟨i,j⟩,rfl⟩ := (joinEquiv q d).surjective t
  change bit (partition q d y (address ((joinEquiv q d).symm (joinEquiv q d (i,j))).1))
    ((joinEquiv q d).symm (joinEquiv q d (i,j))).2.val = _
  rw [Equiv.symm_apply_apply]
  exact partition_bit y i j

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_le (x : Table A n) : population x ≤ n := by
  rw [population_eq]
  simpa using Marks.price_le (flags x)

omit [Fintype A] [DecidableEq A] in
theorem population_pad (x : Table A n) (h : n ≤ m) :
    population (Scan.padded (m:=m) x) = population x := by
  let e : Fin n ↪ Fin m := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  let w := fun i : Fin m => if (Scan.padded x i).1 then 1 else 0
  have hh : ∀ i : Fin m, i ∈ univ → i ∉ univ.map e → w i = 0 := by
    intro i _ hi
    have hn : ¬ i.val < n := fun h' => hi (mem_map.mpr ⟨⟨i.val,h'⟩,mem_univ _,rfl⟩)
    simp [w,Scan.padded,hn,Cell]
  change (∑ i, w i) = _
  rw [← sum_subset (subset_univ (univ.map e)) hh,sum_map]
  apply sum_congr rfl
  intro i _
  simp [w,Scan.padded,e]

theorem readdress_population (x : Queries n (q+d)) (h : n ≤ m) :
    population (readdress q d m x) = population x :=
  population_pad _ h

theorem readdress_ok (x : Queries n (q+d)) (h : n ≤ m) (y : Word (2^(q+d))) :
    QueriesOK (readdress q d m x) (partition q d y) ↔ Answers x y := by
  constructor
  · intro hx i hi
    have he : readdress q d m x (Fin.castLE h i) = splitAddress q d (x i) := by
      simp [readdress,Scan.padded]
    have hh := hx (Fin.castLE h i)
    rw [he,split_bit] at hh
    exact hh hi
  · intro hx j
    by_cases hj : j.val < n
    · have he : readdress q d m x j = splitAddress q d (x ⟨j.val,hj⟩) := by
        simp [readdress,Scan.padded,hj]
      rw [he,split_bit]
      exact hx _
    · simp [readdress,Scan.padded,hj,Cell]

end HexagonV2.Lookup
