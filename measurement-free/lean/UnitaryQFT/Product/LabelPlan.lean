import UnitaryQFT.Product.LabelPeel
import UnitaryQFT.Product.LabelArray

/-! Only the masks travel through the peeling rounds. On retirement
a sender remembers its available ports. A receiver can be used by at
most r of these ports over all rounds, since the candidate sets shrink. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {X Y : Type} [Reg X] [Reg Y] {I : Type} [Fintype I] [DecidableEq I] {d r : ℕ}

def lut (n : ℕ) := 3 * tableCost n

theorem local_bit [Fintype X] (f : X → Bool) : Computes f (lut (width X)) := by
  classical
  exact (table_flags (fun x => (f x,false,false))).map Projection.fst

theorem local_table [Fintype X] (f : X → Y) : Computes f (width Y * lut (width X)) := by
  have hc := Computes.assemble (f:=fun x i => atBit (f x) i)
    (fun i => local_bit (fun x => atBit (f x) i))
  have hp : Projection (Reg.enc (A:=Y)).symm := by
    intro i
    exact .inr ⟨(i,()),fun z => congrFun ((Reg.enc (A:=Y)).apply_symm_apply z) i⟩
  convert hc.map hp using 1
  funext x
  exact ((Reg.enc (A:=Y)).symm_apply_apply _).symm

variable (σ : Fin d → Equiv.Perm I)

def plan (r : ℕ) : ℕ → (I → Bool) → I → Mask d
  | 0 => fun _ _ _ => false
  | t+1 => fun x u => if next σ r x u then plan r t (next σ r x) u
      else if x u then openPorts σ r x u else fun _ => false

def offers (m : I → Mask d) (v : I) (j : Fin d) := m (σ j v) j

omit [Fintype I] [DecidableEq I] in
theorem active (r t : ℕ) (x : I → Bool) (u : I) (j : Fin d)
    (h : plan σ r t x u j = true) : x u = true := by
  cases t with
  | zero => simp [plan] at h
  | succ t =>
    simp only [plan] at h
    split at h
    next ht => exact ((Bool.and_eq_true _ _).mp ht).1
    next => split at h <;> first | assumption | contradiction

omit [Fintype I] [DecidableEq I] in
theorem capacity (r t : ℕ) (x : I → Bool) (v : I) :
    (supp (offers σ (plan σ r t x) v)).card ≤ r := by
  induction t generalizing x with
  | zero => simp [supp,offers,plan]
  | succ t ih =>
    by_cases h : light σ r x v = true
    · refine (card_le_card ?_).trans (show (supp (incoming σ x v)).card ≤ r by
        simpa [light] using h)
      intro j hj
      exact (mem_supp _ _).mpr (active σ r (t+1) x (σ j v) j ((mem_supp (offers σ (plan σ r (t+1) x) v) j).mp hj))
    · refine (card_le_card ?_).trans (ih (next σ r x))
      intro j hj
      simp only [mem_supp,offers,plan] at hj ⊢
      split at hj
      · exact hj
      · split at hj <;> simp [openPorts,outgoing,h] at hj

theorem enough [Nonempty I] (hg : Base.Good σ) (hd : d = 8*r) (hr : 2048 ≤ r)
    (t : ℕ) (x : I → Bool) (hx : 16*(supp x).card ≤ Fintype.card I)
    (ht : (supp x).card < 2^t) (u : I) (hu : x u = true) :
    2*r ≤ (supp (plan σ r t x u)).card := by
  induction t generalizing x with
  | zero =>
    have := card_pos.mpr (show (supp x).Nonempty from ⟨u,by simp [hu]⟩)
    rw [pow_zero] at ht
    omega
  | succ t ih =>
    simp only [plan]
    split
    next hn =>
      have hh := shrink σ hg hd hr x hx
      rw [pow_succ] at ht
      exact ih _ (by omega) (by omega) hn
    next hn =>
      simp only [next,hu,true_and,decide_eq_true_eq,Bool.and_eq_true] at hn
      exact not_lt.mp hn

def planPrice (d : ℕ) := lut d + lut (1+d) + d*lut (2+d+d)

theorem plan_cost (r t : ℕ) :
    Computes (plan σ r t) (Fintype.card I * (t * planPrice d)) := by
  induction t with
  | zero =>
    simpa [plan] using Computes.proj
      (Projection.const (A:=I → Bool) (fun _ : I => fun _ : Fin d => false))
  | succ t ih =>
    have hlight : Computes (light σ r) (Fintype.card I*lut d) := by
      apply Computes.assemble
      intro i
      have hh : Projection (fun x : I → Bool => incoming σ x i) :=
        fun z => .inr ⟨(σ z.1 i,z.2),fun _ => rfl⟩
      have ht := (local_bit (fun v : Mask d => decide ((supp v).card ≤ r))).pre hh
      simp only [Mask,width_array,Fintype.card_fin,width_bool,mul_one] at ht
      exact ht
    have ho : Projection (outgoing σ (A:=Bool)) :=
      fun z => .inr ⟨((σ z.2.1).symm z.1,z.2.2),fun _ => rfl⟩
    let T := (I → Bool) × (I → Mask d)
    let step (z : T) (u : I) := z.1 u && decide ((supp (z.2 u)).card < 2*r)
    have hstep : Computes step (Fintype.card I*lut (1+d)) := by
      apply Computes.assemble
      intro u
      have ht := (local_bit (fun v : Bool × Mask d => v.1 &&
        decide ((supp v.2).card < 2*r))).pre
          (projPair ((get_proj u).comp Projection.fst) ((get_proj u).comp Projection.snd))
      simp only [Mask,width_array,width_prod,Fintype.card_fin,width_bool,mul_one] at ht
      exact ht
    let last (z : (T × (I → Bool)) × (I → Mask d)) (u : I) :=
      if z.1.2 u then z.2 u else if z.1.1.1 u then z.1.1.2 u else fun _ => false
    have hlast : Computes last (Fintype.card I*(d*lut (2+d+d))) := by
      apply Computes.assemble
      intro u
      let F (z : (Bool × Bool) × Mask d × Mask d) :=
        if z.1.1 then z.2.1 else if z.1.2 then z.2.2 else fun _ => false
      have hh : Projection (fun z : (T × (I → Bool)) × (I → Mask d) =>
          ((z.1.2 u,z.1.1.1 u),z.2 u,z.1.1.2 u)) :=
        projPair (projPair ((get_proj u).comp (Projection.snd.comp Projection.fst))
          ((get_proj u).comp (Projection.fst.comp (Projection.fst.comp Projection.fst))))
          (projPair ((get_proj u).comp Projection.snd)
            ((get_proj u).comp (Projection.snd.comp (Projection.fst.comp Projection.fst))))
      have ht := (local_table F).pre hh
      simp only [Mask,width_array,width_prod,Fintype.card_fin,width_bool,mul_one,
        show 1+1+(d+d)=2+d+d by omega] at ht
      exact ht
    have h₁ := (Computes.proj (Projection.self _)).pair (hlight.map ho)
    have h₂ := (Computes.proj (Projection.self _)).pair hstep
    have h₃ := (Computes.proj (Projection.self (T × (I → Bool)))).pair (ih.pre Projection.snd)
    exact (((h₁.seq h₂).seq h₃).seq hlast).mono (by unfold planPrice; apply le_of_eq; ring)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
