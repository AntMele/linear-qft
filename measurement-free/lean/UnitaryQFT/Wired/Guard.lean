import UnitaryQFT.Wired.Sign

/-! Activate a diagonal circuit only on the chosen inputs. The temporary flag is computed, used for control and erased. Two such tests set both coordinate axes to one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {n s d g h : ℕ}

def whenSet (e : Pos A ≃ Fin n) (r c : Circuit A) : Circuit A :=
  hide boolOrder (view (around (mark e r) (conditional e c)) (Equiv.sumComm (Pos Bool) (Pos A)))

theorem whenSet_size {r c : Circuit A} (hr : Size r h) (hc : Size c g) (e : Pos A ≃ Fin n) :
    Size (whenSet e r c) (76*g+608*h+26) := by
  apply (((around_size (mark_size hr e) (hc.conditional e)).view
    (Equiv.sumComm (Pos Bool) (Pos A))).hide boolOrder).mono
  omega

theorem whenSet_has [Fintype A] [DecidableEq A] {r c : Circuit A}
    {f : A → Bool} {v : A → ℂ}
    (hr : Has r (diagonal fun z => if f z then -1 else 1))
    (hc : Has c (diagonal v)) (e : Pos A ≃ Fin n) :
    Has (whenSet e r c) (diagonal fun z => if f z then v z else 1) := by
  have ha := around_has (mark_has hr e) (hc.conditional e)
  have he := (ha.view (Equiv.prodComm _ _) (Equiv.sumComm _ _)
    (by rintro x (i|i) <;> rfl)).hide boolOrder
  convert he using 1
  ext i j
  by_cases hij : i = j
  · subst j
    cases hi : f i <;> simp [ctrl,branches_apply,hi]
  · cases hi : f i <;> simp [ctrl,branches_apply,hij,hi]

def axes (c : Circuit (Shift s)) :=
  whenSet (bothOrder s) (left (nzSign s) (Word s))
    (whenSet (bothOrder s) (right (nzSign s) (Word s)) c)

theorem axes_size {c : Circuit (Shift s)} (hc : Size c g) :
    Size (axes c) (21000000*(g+s+1)) := by
  have hh : Size (nzSign s) (441*s+65) := compare_size s _ _ _
  have he := whenSet_size (hh.left (Word s)) (whenSet_size (hh.right (Word s)) hc
    (bothOrder s)) (bothOrder s)
  exact he.mono (by omega)

theorem axes_has {c : Circuit (Shift s)} {D : Exact.Data s}
    (hc : Has c (Calibration.matrix (Exact.value D d))) :
    Has (axes c) (Calibration.matrix (Exact.value (Seed.axisCell D d) d)) := by
  have ht : Has (nzSign s) (diagonal fun x => if decide (x ≠ 0) then -1 else 1) := by
    simpa [ite_not] using nz_has s
  have he := whenSet_has (f:=fun z => decide (z.1 ≠ 0)) (ht.leftD (Word s))
    (whenSet_has (f:=fun z => decide (z.2 ≠ 0)) (ht.rightD (Word s)) hc (bothOrder s))
    (bothOrder s)
  convert he using 1
  unfold Calibration.matrix
  congr 1
  funext z
  simp [Exact.value,Seed.axisCell_val,ite_or,ite_not]

end UnitaryQFT.Preprocessing.Wired
