import UnitaryQFT.Product.LabelPlan

/-! A sender chooses distinct open ports. Each receiver uses one
slot per offered port. Both choices are local, so we move the large
records only once, after the last round. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {I A : Type} {d r : ℕ} [NeZero d] [NeZero r]

def port (m : Mask d) (k : Fin (2*r)) : Fin d :=
  if h : 2*r ≤ (supp m).card then ((supp m).equivFin.symm (Fin.castLE h k)).val else 0

def rank (m : Mask d) (j : Fin d) : Fin r :=
  if h : j ∈ supp m ∧ (supp m).card ≤ r
  then Fin.castLE h.2 ((supp m).equivFin ⟨j,h.1⟩) else 0

def readPort (m : Mask d) (k : Fin r) : Fin d :=
  if h : k.val < (supp m).card then ((supp m).equivFin.symm ⟨k.val,h⟩).val else 0

omit [NeZero r] in
theorem port_mem {m : Mask d} (h : 2*r ≤ (supp m).card) (k : Fin (2*r)) :
    m (port m k) = true := by
  rw [port,dif_pos h,← mem_supp]
  exact Subtype.property _

omit [NeZero r] in
theorem port_inj {m : Mask d} (h : 2*r ≤ (supp m).card) :
    Function.Injective (port (r:=r) m) := by
  intro i j hij
  rw [port,port,dif_pos h,dif_pos h] at hij
  exact Fin.castLE_injective h ((supp m).equivFin.symm.injective (Subtype.ext hij))

theorem read_rank {m : Mask d} {j : Fin d} (hj : m j = true) (h : (supp m).card ≤ r) :
    readPort m (rank m j : Fin r) = j := by
  have hm := (mem_supp m j).mpr hj
  rw [rank,dif_pos ⟨hm,h⟩,readPort,Fin.coe_castLE,dif_pos ((supp m).equivFin ⟨j,hm⟩).isLt]
  exact congrArg Subtype.val ((supp m).equivFin.symm_apply_apply ⟨j,hm⟩)

abbrev Inputs (I : Type) (r : ℕ) := I × Fin (2*r)
abbrev Outputs (I : Type) (r : ℕ) := I × Fin r
variable (σ : Fin d → Equiv.Perm I)

def dest (m : I → Mask d) (u : Inputs I r) : Outputs I r :=
  let j := port (m u.1) u.2
  let v := (σ j).symm u.1
  (v,rank (offers σ m v) j)

def source (m : I → Mask d) (v : Outputs I r) : Inputs I r :=
  let j := readPort (offers σ m v.1) v.2
  let u := σ j v.1
  (u,Function.invFun (port (r:=r) (m u)) j)

theorem return_slot (t : ℕ) (x : I → Bool) (u : Inputs I r)
    (hu : 2*r ≤ (supp (plan σ r t x u.1)).card) :
    source σ (plan σ r t x) (dest σ (plan σ r t x) u) = u := by
  let m := plan σ r t x
  let j := port (m u.1) u.2
  let v := (σ j).symm u.1
  have he : σ j v = u.1 := Equiv.apply_symm_apply _ _
  have hm : offers σ m v j = true := by
    rw [offers,he]
    exact port_mem hu _
  have hr := read_rank hm (capacity σ r t x v)
  change source σ m (v,rank (offers σ m v) j) = u
  simp only [source,hr,he]
  exact Prod.ext rfl (Function.leftInverse_invFun (port_inj hu) u.2)

variable [Fintype I] [DecidableEq I] [Reg A]

def forwardPrice (d : ℕ) := lut (d+d*d)
def backwardPrice (d r : ℕ) := lut (d*d+d*(2*r))

theorem dest_cost {B : Type} [Reg B] (label : Outputs I r → B) :
    Computes (fun m u => label (dest σ m u))
      (Fintype.card (Inputs I r) * (width B * forwardPrice d)) := by
  apply Computes.assemble
  intro u
  let f (z : Mask d × (Fin d → Mask d)) :=
    let j := port z.1 u.2
    label ((σ j).symm u.1,rank (z.2 j) j)
  have ho : Projection (offers σ) :=
    fun z => .inr ⟨(σ z.2.1 z.1,z.2.1,z.2.2),fun _ => rfl⟩
  have hp : Projection (fun m : I → Mask d => fun j : Fin d =>
      offers σ m ((σ j).symm u.1)) :=
    fun z => ((get_proj ((σ z.1).symm u.1)).comp ho) z.2
  have hh := (local_table f).pre (projPair (get_proj u.1) hp)
  simp only [Mask,width_prod,width_array,Fintype.card_fin,width_bool,mul_one] at hh
  exact hh

def moveRecords (m : I → Mask d) (y : Inputs I r → A) (v : Outputs I r) :=
  y (source σ m v)

theorem source_cost (A : Type) [Reg A] :
    Computes (fun z : (I → Mask d) × (Inputs I r → A) => moveRecords σ z.1 z.2)
      (Fintype.card (Outputs I r) * (width A * backwardPrice d r)) := by
  apply Computes.assemble
  intro v
  let Z := (I → Mask d) × (Inputs I r → A)
  let f (z : (Fin d → Mask d) × (Fin d → Fin (2*r) → Bool)) :=
    let j := readPort (fun e => z.1 e e) v.2
    z.2 j (Function.invFun (port (r:=r) (z.1 j)) j)
  have hu : Projection (fun z : Z => fun j : Fin d => z.1 (σ j v.1)) :=
    fun i => .inr ⟨.inl (σ i.1 v.1,i.2),fun _ => rfl⟩
  have hh (i : Pos A) :
      Computes (fun z : Z => atBit (moveRecords σ z.1 z.2 v) i) (backwardPrice d r) := by
    have hv : Projection (fun z : Z => fun j : Fin d => fun k : Fin (2*r) =>
        atBit (z.2 (σ j v.1,k)) i) :=
      fun l => .inr ⟨.inr ((σ l.1 v.1,l.2.1),i),fun _ => rfl⟩
    have he := (local_bit f).pre (projPair hu hv)
    simp only [Mask,width_prod,width_array,Fintype.card_fin,width_bool,mul_one] at he
    exact he
  have hp : Projection (Reg.enc (A:=A)).symm := by
    intro i
    exact .inr ⟨(i,()),fun z => congrFun ((Reg.enc (A:=A)).apply_symm_apply z) i⟩
  convert (Computes.assemble (f:=fun z : Z => fun i => atBit (moveRecords σ z.1 z.2 v) i)
    hh).map hp using 1
  funext z
  exact ((Reg.enc (A:=A)).symm_apply_apply _).symm

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
