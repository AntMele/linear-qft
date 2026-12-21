import UnitaryQFT.Encoding.Mux

/-! A reversible function returning a rejection bit, a sign bit and
the arguments of the local phases suffices to realize a signed sample. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y I B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg I] [Fintype I] [DecidableEq I] [Reg B] [Fintype B] [DecidableEq B]
  {c g a m : ℕ}

def controlPair (z : Option (Bool × Y)) : Bits 2 :=
  ![z.isNone, z.elim false Prod.fst]

def signal (z : Bits 2) := flag (if z 0 then none else some (z 1,false))

omit [Reg Y] [Fintype Y] [DecidableEq Y] in
theorem signal_eq (z : Option (Bool × Y)) : signal (controlPair z) = flag z := by
  rcases z with _|⟨(_|_),_⟩ <;> rfl

omit [Reg Y] [Fintype Y] [DecidableEq Y] in
theorem signal_cost {d : Word m → Option (Bool × Y)}
    (h : Computes (fun i => controlPair (d i)) c) :
    Gates 3 (multiplex (fun i => onRight X (flag (d i)))) (2*c+20000) (c+6) := by
  have ht := bit_table (fun x : Bits 2 =>
    (flag_gates (if x 0 then none else some (x 1,false))).right X)
  have he := computed_mux h ht
  change Gates _ (multiplex (fun i => onRight X (signal (controlPair (d i))))) _ _ at he
  simp_rw [signal_eq] at he
  exact he.mono (by simp [Bits,tableCost]; omega) (by simp [Bits];omega)

theorem route_cost {d : Word m → Option (Bool × Y)}
    (h : Computes (fun i => loadValue (d i)) c) :
    Gates 3 (multiplex (fun i => perm (route (X:=X) (B:=B) (d i))))
      (width Y+c) (width Y+c) := by
  have ha := (Wiring.assoc X Y (Word m)).trans
    ((Wiring.refl X).prod (Wiring.comm Y (Word m)))
  have hb := (Wiring.swapLast (X × Y) B (Word m)).trans (ha.prod (Wiring.refl B))
  have hc := (Wiring.swapLast ((X × Y) × B) Bool (Word m)).trans (hb.prod (Wiring.refl Bool))
  let f := fun i => loadValue (d i)
  have he : Reversible 3 (write f) (width Y+c) (width Y+c) := copy_compute h
  apply ((((he.right X).left B).left Bool).view hc).gate.congr
  ext ⟨⟨⟨⟨x,y⟩,b⟩,v⟩,i⟩ ⟨⟨⟨⟨z,u⟩,r⟩,t⟩,j⟩
  change (if ((((x,y),b),v),i) = ((((z,xorSubset univ u (f j)),r),t),j)
    then (1:ℂ) else 0) = _
  by_cases h : i = j <;> simp [h,multiplex,perm,route,write,useOn,f]

end UnitaryQFT.Encoding
