import UnitaryQFT.Product.AcceptScan
import UnitaryQFT.Synthesis.TranscriptCutoff
import UnitaryQFT.Synthesis.Flags

/-! Elementary operations of a descending plane pass. A computed state
can control a circuit that changes its source as long as that circuit
preserves the value needed by the inverse computation. -/
noncomputable section
namespace UnitaryQFT.Product.Accept
open LinearQFT LinearQFT.Circuit Finset Seed Matrix
open Encoding hiding Bits
variable {A S R : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg S] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {c g k m : ℕ}

theorem restrict_cost {f : A → S} (hf : Computes f c) {U : Sq (A × S)}
    (hu : Compiles U g) :
    Compiles (U.submatrix (fun i => (i,f i)) (fun i => (i,f i))) (g+2*c+3*width S) := by
  have hw : Reversible 3 (writeEquiv f) (width S+c) (width S+c) := copy_compute hf
  have hc := Compiles.of_gate hw.gate
  have hr := (hc.mul (hu.mul hc)).hide
  convert hr.mono (by omega : _ ≤ g+2*c+3*width S) using 1
  ext i j
  rw [read_block,move_perm (writeEquiv f),LinearQFT.perm_mul,← move_perm,move_col]
  change U _ _ = U (write f (i,zeros S)) (write f (j,zeros S))
  rw [write_zero,write_zero]

theorem flag_cost {f : A → Bool × Bool × Bool} (hf : Computes f c) :
    Compiles (diagonal (fun x => flagValue (f x))) (2*c+12) := by
  have h : FlagCircuit (fun x => flagValue (f x)) (3+c) := by
    refine ⟨writeEquiv f,?_,?_⟩
    · have h : Reversible 3 (writeEquiv f) (width (Bool × Bool × Bool)+c)
          (width (Bool × Bool × Bool)+c) := copy_compute hf
      simpa only [width_prod,width_bool] using h
    · intro x
      have hh := write_zero f x
      rw [zeros_prod,zeros_prod,zeros_bool] at hh
      change flagValue (write f _).2 = _
      rw [hh]
  exact h.diagonal_cost.mono (by omega)

theorem character_cost {p q : A → Bits k} (h : Computes (fun x => (p x,q x)) c) :
    Compiles (diagonal (fun x => character (p x) (q x))) (2*c+112*k+12) := by
  let f := fun z : Bits k × Bits k => fun i => z.1 i && z.2 i
  have hp (i : Fin k) : Projection (fun z : Bits k × Bits k => z.1 i) :=
    fun u => .inr ⟨Sum.inl (i,u),fun _ => rfl⟩
  have hq (i : Fin k) : Projection (fun z : Bits k × Bits k => z.2 i) :=
    fun u => .inr ⟨Sum.inr (i,u),fun _ => rfl⟩
  have hf (i : Fin k) : Computes (fun z => f z i) 51 :=
    Computes.conjunction (.proj (hp i)) (.proj (hq i))
  obtain ⟨b,hb,he⟩ := Sparse.parity_compute (f:=f) hf
  rw [Fintype.card_fin] at hb
  have hp : Projection (fun t : Bool => (false,t,false)) :=
    projPair (Projection.const _) (projPair (Projection.self _) (Projection.const _))
  have hg := flag_cost ((h.seq hb).map hp)
  convert hg.mono (by omega : _ ≤ 2*c+112*k+12) using 2
  funext x
  simpa only [flagValue,Bool.false_eq_true,if_false,mul_one] using (he (p x,q x)).symm

def fourier (R : Type) [Fintype R] : Sq (R → Bool) :=
  parallel (fun _ : R => hadamard)

omit [DecidableEq R] in
theorem fourier_entry (x y : R → Bool) :
    fourier R x y = sc (Fintype.card R) * character x y := by
  have he (s t : Bool) : hadamard s t = sc 1 * charBit s t := by
    cases s <;> cases t <;> simp [LinearQFT.hadamard,charBit]
  rw [sc_digits (Fintype.card R)]
  simp [fourier,parallel,he,prod_mul_distrib,character]

theorem fourier_cost (R : Type) [Fintype R] [DecidableEq R] :
    Gates 3 (fourier R) (Fintype.card R) 0 := by
  let e := (Fintype.equivFin R).symm
  let h := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hw : Wiring h := fun j => ⟨(e j.1,j.2),fun _ => rfl⟩
  have hu := (Gates.array (P:=3) (fun _ : Fin (Fintype.card R) => hadamard)
    (fun _ => Gates.H)).view hw
  rw [mul_one] at hu
  apply hu.congr
  ext i j
  exact Fintype.prod_equiv e _ _ fun _ => rfl

def gate (j : Fin m) (A S R : Type) [DecidableEq A] [DecidableEq S] [Fintype R] [DecidableEq R] :
    Sq ((A × Planes R m) × S) :=
  onLeft (onRight A ((onLeft (fourier R) _).submatrix (Equiv.funSplitAt j _)
    (Equiv.funSplitAt j _))) S

theorem gate_cost (j : Fin m) :
    Compiles (gate j A S R) (Fintype.card R) := by
  have hu := ((((fourier_cost R).left ({l : Fin m // l ≠ j} → R → Bool)).view
    (Wiring.split j (R → Bool))).right A).left S
  exact (Compiles.of_gate hu).mono (by omega)


omit [Reg A] [Reg S] [Fintype A] [Fintype S] in
theorem gate_entry (j : Fin m) (x y : A) (s t : Planes R m) (a b : S) :
    gate j A S R ((x,s),a) ((y,t),b) =
      if a=b ∧ x=y ∧ (∀ l ≠ j, s l = t l) then fourier R (s j) (t j) else 0 := by
  let e := Equiv.funSplitAt j (R → Bool)
  have he : (e s).2 = (e t).2 ↔ ∀ l ≠ j, s l = t l :=
    ⟨fun h l hl => congrFun h ⟨l,hl⟩,fun h => funext (fun z => h z.val z.property)⟩
  change onLeft _ S ((x,s),a) ((y,t),b) = _
  rw [onLeft_apply,onRight_apply,submatrix_apply,onLeft_apply]
  change (if a=b then (if x=y then
    (if (e s).2 = (e t).2 then fourier R (s j) (t j) else 0) else 0) else 0) = _
  simp only [he, ← ite_and]

omit [Reg A] [Reg S] in
theorem gate_mul (j : Fin m) (x : A) (s : Planes R m) (a : S)
    (V : Sq ((A × Planes R m) × S)) (i : (A × Planes R m) × S) :
    (gate j A S R * V) ((x,s),a) i =
    ∑ v, fourier R (s j) v * V ((x,Function.update s j v),a) i := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun v => ((x,Function.update s j v),a)) ?_ _ _ ?_ ?_
  · intro u v h
    simpa using congrArg (fun z => z.1.2 j) h
  · rintro ⟨⟨y,t⟩,b⟩ hn
    rw [gate_entry,if_neg,zero_mul]
    rintro ⟨rfl,rfl,ht⟩
    apply hn
    refine ⟨t j,?_⟩
    have hu : Function.update s j (t j) = t := by
      funext l
      by_cases hl : l = j
      · subst l; exact Function.update_self j (t j) s
      · rw [Function.update_of_ne hl,ht l hl]
    exact congrArg (fun y => ((x,y),a)) hu
  · intro v
    rw [gate_entry,if_pos,Function.update_self]
    exact ⟨rfl,rfl,fun l hl => (Function.update_of_ne hl _ _).symm⟩

end UnitaryQFT.Product.Accept
