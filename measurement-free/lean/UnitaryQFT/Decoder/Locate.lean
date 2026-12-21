import UnitaryQFT.Decoder.Recursive

/-! A linear circuit for one complete bucket. The upward pass combines
two children's parities and locators, and the downward pass enables the
unique address indicated by an odd bucket. -/

noncomputable section
namespace UnitaryQFT.Voting.Locate
open LinearQFT LinearQFT.Circuit Finset Encoding

abbrev Addr (n : ℕ) := Fin n → ZMod 2
abbrev Table (n : ℕ) := Addr n → Bool
abbrev Wire (n : ℕ) := Bool × LinearQFT.Bits n

variable {n : ℕ}

def toBit (z : ZMod 2) := decide (z ≠ 0)

def split (n : ℕ) : (ZMod 2 × Addr n) ≃ Addr (n+1) :=
  Fin.consEquiv (fun _ => ZMod 2)

def fold (x : Table n) : ZMod 2 × Addr n :=
  ∑ i, if x i then (1,i) else 0

def bits (z : ZMod 2 × Addr n) : Wire n := (toBit z.1,fun j => toBit (z.2 j))

def half (v : ZMod 2) (x : Table (n+1)) : Table n := fun i => x (split n (v,i))

def merge (z : Wire n × Wire n) : Wire (n+1) :=
  (z.1.1 ^^ z.2.1, Fin.cons z.2.1 (fun j => z.1.2 j ^^ z.2.2 j))

theorem bit_add (a b : ZMod 2) : toBit (a+b) = (toBit a ^^ toBit b) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem halves (x : Table (n+1)) :
    bits (fold x) = merge (bits (fold (half 0 x)),bits (fold (half 1 x))) := by
  have hh : (univ : Finset (ZMod 2)) = {0,1} := by decide
  unfold merge bits fold
  rw [← Equiv.sum_comp (split n),Fintype.sum_prod_type,hh,sum_insert (by decide),sum_singleton]
  apply Prod.ext
  · simp [bit_add,Prod.fst_sum,half,apply_ite Prod.fst]
  · funext j
    cases j using Fin.cases with
    | zero =>
      simp [split,Fin.consEquiv,Prod.snd_sum,Prod.fst_sum,sum_apply,
        apply_ite Prod.snd,apply_ite Prod.fst,ite_apply,half]
    | succ i =>
      simp [split,Fin.consEquiv,Prod.snd_sum,sum_apply,apply_ite Prod.snd,ite_apply,half,bit_add]

private theorem merge_cost (n : ℕ) : Computes (@merge n) (5*(n+1)) := by
  let X := Wire n × Wire n
  let f (z : X) (j : Fin n) := z.1.2 j ^^ z.2.2 j
  have hf : Computes f (n*5) := by
    rw [show n*5 = Fintype.card (Fin n)*5 by rw [Fintype.card_fin]]
    apply Computes.assemble
    intro i
    have hl : Projection (fun z : X => z.1.2 i) :=
      fun j => .inr ⟨Sum.inl (Sum.inr (i,j)),fun _ => rfl⟩
    have hr : Projection (fun z : X => z.2.2 i) :=
      fun j => .inr ⟨Sum.inr (Sum.inr (i,j)),fun _ => rfl⟩
    exact Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)
  have hl : Projection (fun z : X => z.1.1) := Projection.fst.comp Projection.fst
  have hr : Projection (fun z : X => z.2.1) := Projection.fst.comp Projection.snd
  have hp : Projection (fun z : Bool × LinearQFT.Bits n => Fin.cons z.1 z.2 : Bool × LinearQFT.Bits n → LinearQFT.Bits (n+1)) := by
    rintro ⟨j,b⟩
    cases j using Fin.cases with
    | zero => exact .inr ⟨Sum.inl b,fun _ => rfl⟩
    | succ i => exact .inr ⟨Sum.inr (i,b),fun _ => rfl⟩
  have ha := Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)
  exact (ha.pair (((Computes.proj hr).pair hf).map hp)).mono (by omega)


theorem upward (n : ℕ) :
    Computes (fun x : Table n => bits (fold x)) (10*2^n-5*(n+2)) := by
  induction n with
  | zero =>
    have hp : Projection (fun x : Table 0 => bits (fold x)) := by
      rintro (j|⟨j,_⟩)
      · refine .inr ⟨(default,j),fun x => ?_⟩
        simp [bits,fold,toBit,apply_ite Prod.fst]
        exact congrArg x (Subsingleton.elim _ _)
      · exact Fin.elim0 j
    exact Computes.proj hp
  | succ n ih =>
    have hh (v : ZMod 2) : Projection (half (n:=n) v) :=
      fun j => .inr ⟨(split n (v,j.1),j.2),fun _ => rfl⟩
    rw [show (fun x : Table (n+1) => bits (fold x)) =
      (fun x => merge (bits (fold (half 0 x)),bits (fold (half 1 x)))) from funext halves]
    apply (((ih.pre (hh 0)).pair (ih.pre (hh 1))).seq (merge_cost n)).mono
    have := Nat.lt_two_pow_self (n:=n)
    rw [pow_succ]
    omega

def enable (z : Wire n) (i : Addr n) := z.1 && decide (z.2 = fun j => toBit (i j))

def child (v : ZMod 2) (z : Wire (n+1)) : Wire n :=
  (z.1 && decide (z.2 0 = toBit v),fun j => z.2 j.succ)

private theorem child_cost (n : ℕ) (v : ZMod 2) : Computes (@child n v) 56 := by
  have ha : Projection (fun z : Wire (n+1) => z.2 0) :=
    fun j => .inr ⟨Sum.inr (0,j),fun _ => rfl⟩
  have hb : Projection (fun z : Wire (n+1) => fun j : Fin n => z.2 j.succ) :=
    fun p => .inr ⟨Sum.inr (p.1.succ,p.2),fun _ => rfl⟩
  have hc : Computes (fun z : Wire (n+1) => decide (z.2 0 = toBit v)) 5 := by
    cases he : toBit v
    · simpa using (Computes.proj ha).negate
    · simpa using (Computes.proj ha).mono (by decide : 0 ≤ 5)
  exact ((Computes.proj Projection.fst).conjunction hc).pair (Computes.proj hb)

theorem downward (n : ℕ) : Computes (@enable n) (112*2^n-112) := by
  induction n with
  | zero =>
    have he (z : Wire 0) (i : Addr 0) : enable z i = z.1 := by
      simp [enable,Subsingleton.elim z.2 (fun j => toBit (i j))]
    exact Computes.proj fun p => .inr ⟨Sum.inl p.2,fun z => by exact he z p.1⟩
  | succ n ih =>
    let join (w : Table n × Table n) (i : Addr (n+1)) :=
      if i 0 = 0 then w.1 (fun j => i j.succ) else w.2 (fun j => i j.succ)
    have hj : Projection join := by
      rintro ⟨i,p⟩
      by_cases h : i 0 = 0
      · exact .inr ⟨Sum.inl ((fun j => i j.succ),p),fun z => by simp only [at_array,join,h,if_true]; rfl⟩
      · exact .inr ⟨Sum.inr ((fun j => i j.succ),p),fun z => by simp only [at_array,join,h,if_false]; rfl⟩
    have he : (@enable (n+1)) = fun z => join (enable (child 0 z),enable (child 1 z)) := by
      funext z i
      have hh : z.2 = (fun j => toBit (i j)) ↔
          z.2 0 = toBit (i 0) ∧ (fun j : Fin n => z.2 j.succ) = fun j => toBit (i j.succ) := by
        rw [funext_iff,Fin.forall_fin_succ,← funext_iff]
      rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) (i 0) with hv|hv <;>
        simp [enable,join,child,hh,hv,Bool.and_assoc]
    rw [he]
    apply ((((child_cost n 0).seq ih).pair ((child_cost n 1).seq ih)).map hj).mono
    have := Nat.two_pow_pos n
    rw [pow_succ]
    omega

theorem bit_inj : Function.Injective toBit := by
  unfold Function.Injective
  decide

theorem enable_bits (z : ZMod 2 × Addr n) (i : Addr n) :
    enable (bits z) i = decide (z = (1,i)) := by
  apply Bool.eq_iff_iff.mpr
  have he : ∀ a : ZMod 2, toBit a = true ↔ a = 1 := by decide
  simp [enable,bits,he,Prod.ext_iff,funext_iff,bit_inj.eq_iff]

theorem bucket (n : ℕ) :
    Computes (fun (x : Table n) i => decide (fold x = (1,i))) (122*2^n) := by
  simp_rw [← enable_bits]
  exact ((upward n).seq (downward n)).mono (by omega)

end UnitaryQFT.Voting.Locate
