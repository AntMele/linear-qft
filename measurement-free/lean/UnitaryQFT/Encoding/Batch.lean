import UnitaryQFT.Encoding.Extra

/-! Physical circuits for the reversible arithmetic of a summand.
The gate lists for arithmetic and their inverses do not include the local
phase evaluations or preparation of the signed averaging coefficients. -/

noncomputable section
namespace UnitaryQFT.Encoding
set_option synthInstance.maxSize 1024
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {I J K D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Reg D] [Fintype D] [DecidableEq D]
  {s k c d : ℕ}

def write {Y : Type} [Reg Y] (f : D → Y) : D × Y → D × Y :=
  useOn (fun x y => xorSubset univ y (f x))

omit [Reg D] [Fintype D] [DecidableEq D] in
theorem write_zero {Y : Type} [Reg Y] (f : D → Y) (x : D) : write f (x,zeros Y) = (x,f x) :=
  Prod.ext rfl (xorSubset_zero _)

omit [Reg D] [Fintype D] [DecidableEq D] in
theorem write_involutive {Y : Type} [Reg Y] (f : D → Y) (z : D × Y) :
    write f (write f z) = z := by
  refine Prod.ext rfl (bit_ext ?_)
  intro i
  simp [write,useOn]

def writeCost (s c r : ℕ) := 2*r*s + c*addBudget s

theorem shift_gates {a : D → Args I J} (h : Eval s (fun z => words s (a z)) d) :
    let b := writeCost s d (Fintype.card I + Fintype.card J)
    Gates 3 (move (write (fun z => words s (a z)))) b b := by
  have hw : width (Input I s × Input J s) =
      2*(Fintype.card I+Fintype.card J)*s := by simp [Input]; ring
  simpa only [hw,writeCost,write] using
    (copy_compute (f := fun z => words s (a z)) (a := d*addBudget s) h)

theorem combined_gates {E : Matrix K J ℤ} (he : Both E c)
    {a : D → Args I J} {z : D → V K k}
    (h : Eval s (fun x => words s (a x)) d) (hp : Projection z) :
    let b := writeCost s (extraCost c d (Fintype.card J) (Fintype.card K))
      (Fintype.card I + Fintype.card J + Fintype.card K)
    Gates 3 (move (write (fun x => extra s E (a x) (z x)))) b b := by
  have hw : width (Outputs I J K s) =
      2*(Fintype.card I+Fintype.card J+Fintype.card K)*s := by simp [Outputs,Input]; ring
  simpa only [hw,writeCost,write] using
    (copy_compute (f := fun x => extra s E (a x) (z x))
      (a := extraCost c d (Fintype.card J) (Fintype.card K)*addBudget s)
      (eval_extra he h hp))

omit [Fintype D] [DecidableEq D] in
theorem Eval.pre {X Y : Type} [Reg X] [Reg Y] {f : D → X} {g : X → Y}
    (h : Eval s g d) (hp : Projection f) : Eval s (fun z => g (f z)) d :=
  Computes.pre h hp

/-- The mask matrix is fixed in this circuit. Its forward and transpose
addition counts are both bounded by d. -/
theorem fixed_batch {G H : Matrix J I ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) c) (he : Both E c)
    {M : Matrix J J ℤ} (hm : Both M d) (s k : ℕ) :
    let n := Fintype.card I
    let m := Fintype.card J
    let l := Fintype.card K
    let t := shiftCost c (2*d+2*m+1) n m
    let b := writeCost s (extraCost c t m l) (n+m+l)
    Gates 3 (move (write (fun x : Source I J s × V K k =>
      extra s E (shiftedArgs G H M x.1) x.2))) b b :=
  combined_gates (a := fun x : Source I J s × V K k => shiftedArgs G H M x.1)
    he ((eval_shifted hg hm s).pre (Projection.fst (B := V K k))) Projection.snd

/-- All four orientations needed in the encoder shears. -/
def HasShears (A : Matrix J I ℤ) (s b : ℕ) : Prop :=
  Gates 3 (move (shear (applyWords (s := s) A))) b b ∧
  Gates 3 (move (unshear (applyWords (s := s) A))) b b ∧
  Gates 3 (move (shear (applyWords (s := s) Aᵀ))) b b ∧
  Gates 3 (move (unshear (applyWords (s := s) Aᵀ))) b b

theorem both_shears {A : Matrix J I ℤ} (h : Both A c)
    (hi : Fintype.card I ≤ 2*c) (hj : Fintype.card J ≤ 2*c) (s : ℕ) :
    HasShears A s (shearBudget s c (2*c)) := by
  obtain ⟨hu,hv⟩ := network_gates h.1 s
  obtain ⟨hw,hz⟩ := network_gates h.2 s
  have hb (m : ℕ) (hm : m ≤ 2*c) : shearBudget s c m ≤ shearBudget s c (2*c) :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _) _
  exact ⟨hu.mono (hb _ hj) (hb _ hj), hv.mono (hb _ hj) (hb _ hj),
    hw.mono (hb _ hi) (hb _ hi), hz.mono (hb _ hi) (hb _ hi)⟩

/-- A single pair of encoders with the distances of Appendix J and
linear gate and scratch bounds for every word width simultaneously. -/
theorem physical_codes :
    ∃ (α : ℝ) (C : ℕ), 0 < α ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      ∃ (R K : Type) (_ : Fintype R) (_ : Fintype K) (_ : DecidableEq R) (_ : DecidableEq K)
        (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ),
        Codes α C G H E ∧ ∀ s,
          let b := shearBudget s (C * Fintype.card I) (2 * (C * Fintype.card I))
          HasShears (encoder G H) s b ∧ HasShears E s b := by
  classical
  obtain ⟨α,C,hα,h⟩ := codes_exist
  refine ⟨α,C,hα,?_⟩
  intro I _ _ _
  obtain ⟨R,K,fr,fk,G,H,E,hc⟩ := h I
  refine ⟨R,K,fr,fk,inferInstance,inferInstance,G,H,E,hc,fun s => ?_⟩
  have hx := hc.input_size
  have hy := hc.groups_size
  have hz := hc.extra_size
  exact ⟨both_shears hc.group_cost (by rw [Fintype.card_sum]; omega) (by omega) s,
    both_shears hc.extra_cost (by omega) (by omega) s⟩

end UnitaryQFT.Encoding
