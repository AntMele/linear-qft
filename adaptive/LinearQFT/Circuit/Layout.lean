import LinearQFT.Circuit.Register
import LinearQFT.Blocks.Factorization

/-! Useful changes of view. Each is verified on individual qubit coordinates. -/

noncomputable section
namespace LinearQFT.Circuit

variable {A B C I : Type} [Reg A] [Reg B] [Reg C]

def singleOut (i : Pos A) : A ≃ Bool × ({j : Pos A // j ≠ i} → Bool) :=
  Reg.enc.trans (Equiv.funSplitAt i _)

@[simp] theorem singleOut_fst (i : Pos A) (x : A) : (singleOut i x).1 = atBit x i := rfl
@[simp] theorem singleOut_snd (i : Pos A) (x : A) (j : {j : Pos A // j ≠ i}) :
    (singleOut i x).2 j = atBit x j := rfl

def splitPair (i j : Pos A) (h : j ≠ i) :=
  let k := (⟨j,h⟩ : {j : Pos A // j ≠ i})
  ((singleOut i).trans (Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.funSplitAt k Bool))).trans (Equiv.prodAssoc _ _ _).symm

@[simp] theorem splitPair_fst (i j : Pos A) (h : j ≠ i) (x : A) :
    (splitPair i j h x).1 = (atBit x i, atBit x j) := rfl

namespace Wiring

theorem single (i : Pos A) : Wiring (singleOut i) := by
  rintro (a|⟨j,t⟩)
  · exact ⟨i, fun _ => rfl⟩
  · exact ⟨j.val, fun _ => rfl⟩

theorem split [Fintype I] [DecidableEq I] (i : I) (A : Type) [Reg A] :
    Wiring (Equiv.funSplitAt i A) := by
  rintro (j|⟨k,j⟩)
  · exact ⟨(i,j), fun _ => rfl⟩
  · exact ⟨(k.val,j), fun _ => rfl⟩

theorem pair (i j : Pos A) (h : j ≠ i) : Wiring (splitPair i j h) :=
  ((single i).trans ((refl _).prod (split _ _))).trans (assoc _ _ _).symm

theorem array [Fintype I] [DecidableEq I] {e : A ≃ B} (he : Wiring e) :
    Wiring (Equiv.piCongrRight (fun _ : I => e)) := by
  rintro ⟨i,j⟩
  obtain ⟨k,hk⟩ := he j
  exact ⟨(i,k), fun x => hk (x i)⟩

theorem cons (A : Type) [Reg A] (k : ℕ) :
    Wiring (Fin.consEquiv (fun _ : Fin (k+1) => A)).symm := by
  rintro (j|⟨i,j⟩)
  · exact ⟨(0,j),fun _ => rfl⟩
  · exact ⟨(i.succ,j),fun _ => rfl⟩

theorem swapLast (A B C : Type) [Reg A] [Reg B] [Reg C] :
    Wiring (((Equiv.prodAssoc A B C).trans
      (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm) :=
  ((assoc _ _ _).trans ((refl _).prod (comm _ _))).trans (assoc _ _ _).symm

theorem cast {a b : ℕ} (e : a = b) : Wiring (castWord e) := by
  subst b
  exact refl _

theorem join (a b : ℕ) : Wiring (joinEquiv a b) := by
  intro i
  change Fin (a+b) at i
  by_cases hi : i.val < b
  · refine ⟨Sum.inr (⟨i.val,hi⟩ : Fin b), ?_⟩
    rintro ⟨x,y⟩
    change (joinWord x y).val.testBit i.val = y.val.testBit i.val
    rw [← join_low x y, Nat.testBit_mod_two_pow]
    simp [hi]
  · refine ⟨Sum.inl (⟨i.val-b,by omega⟩ : Fin a), ?_⟩
    rintro ⟨x,y⟩
    change (joinWord x y).val.testBit i.val = x.val.testBit (i.val-b)
    rw [← join_high x y, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem out (a b : ℕ) : Wiring (Blocks.packOut a b) :=
  (comm _ _).trans ((join _ _).trans (cast _))

end Wiring
end LinearQFT.Circuit
