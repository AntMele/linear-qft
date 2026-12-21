import UnitaryQFT.Encoding.ControlSign

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
variable {K : Type} [Fintype K] [DecidableEq K] {a s j : ℕ}

def oneHot (s : ℕ) (u : Word a) (i : Fin s) := decide (u.val = i.val)

def previousBit (i : Fin s) (x : Bits s) : Bool :=
  if h : i.val = 0 then true else x ⟨i.val-1, by omega⟩

theorem previous_project (i : Fin s) : Projection (previousBit i) := by
  intro p
  by_cases h : i.val = 0
  · exact .inl ⟨true,fun x => by simp [previousBit,h]⟩
  · exact .inr ⟨(⟨i.val-1, by omega⟩,p),fun x => by simp [previousBit,h]⟩

/-- Adjacent bits of the unary mask differ exactly at the chosen index. -/
theorem oneHot_cost (a s : ℕ) :
    Computes (oneHot (a:=a) s) (112*2^a+s*56) := by
  let f := fun (x : Bits s) (i : Fin s) => previousBit i x && !x i
  have hh (i : Fin s) : Projection (fun x : Bits s => x i) :=
    fun p => .inr ⟨(i,p),fun _ => rfl⟩
  have hu := Computes.assemble (f:=f) (fun i =>
    (Computes.proj (previous_project i)).conjunction (Computes.proj (hh i)).negate)
  rw [Fintype.card_fin] at hu
  have he : oneHot (a:=a) s = fun x : Word a => f (thermometer s x.val) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    (by_cases h : i.val = 0 <;> simp [oneHot,f,previousBit,h,thermometer]); omega
  rw [he]
  exact (unary_compute s a).seq hu

def selectBits (v : Bits s × V K s) (i : K) :=
  !decide (∀ j : Fin s, (!(v.1 j && bit (v.2 i) (s-(j.val+1)))) = true)

theorem selectBits_cost (s : ℕ) :
    Computes (selectBits (K:=K) (s:=s)) (Fintype.card K*(s*107+5)) := by
  apply Computes.assemble
  intro i
  have ha (j : Fin s) : Projection (fun v : Bits s × V K s => v.1 j) :=
    fun p => .inr ⟨.inl (j,p),fun _ => rfl⟩
  have hb (j : Fin s) : Projection (fun v : Bits s × V K s => bit (v.2 i) (s-(j.val+1))) :=
    fun _ => .inr ⟨.inr (i,(⟨s-(j.val+1),by omega⟩:Fin s)),fun _ => rfl⟩
  have hu := (Computes.every (f:=fun v : Bits s × V K s => fun j : Fin s =>
    !(v.1 j && bit (v.2 i) (s-(j.val+1))))
    (fun j => ((Computes.proj (ha j)).conjunction (Computes.proj (hb j))).negate)).negate
  rw [Fintype.card_fin] at hu
  convert hu using 1
  funext v
  simp [selectBits]

theorem leading_low (u : Word s) (hj : j < s) :
    bit (divideWord hj u).1 0 = bit u (s-(j+1)) := by
  have he (n : ℕ) [NeZero n] (z : Fin n) : ((ZMod.finEquiv n) z).val = z.val := by
    cases n
    · exact (Fin.elim0 z)
    · rfl
  have hh (n : ℕ) [NeZero n] (z : ZMod n) : ((ZMod.finEquiv n).symm z).val = z.val := by
    rw [← he,RingEquiv.apply_symm_apply]
  have hv : (divideWord hj u).1.val = u.val / 2^(s-(j+1)) := by
    simp [divideWord,finProdFinEquiv_symm_apply,he,Fin.divNat]
    exact congrArg (fun x => x / 2^(s-(j+1))) (hh _ u)
  rw [bit,hv,Nat.testBit_div_two_pow]
  simp [bit]

omit [Fintype K] [DecidableEq K] in
theorem selectBits_eq (v : V K s) (u : Word a) (hu : u.val < s) :
    selectBits (oneHot s u,v) = fun i => bit (leading hu v i) 0 := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [leading,leading_low]
  simp [selectBits,oneHot]
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [hj]
  · intro h
    exact ⟨⟨u.val,hu⟩,rfl,h⟩

end UnitaryQFT.Encoding.Sparse
