import HexagonV2.Marks.Layer

/-!
# Charging only the branches that lead to a marked leaf

Each marked leaf has at most one ancestor at each level.
All unused branches retain unrestricted independent bits.
-/

noncomputable section
namespace HexagonV2.Marks
open LinearQFT LinearQFT.Circuit Finset

variable {A B C I J : Type} [Reg A] [Reg B] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ}

open HexagonV2.Physical HexagonV2.Scan

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


structure Raw (n g d s : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Leaves n → Coins
  expected : Leaves n → Coins
  run : Bool × Coins → Leaves n × Coins × Coins
  width_le : width Coins + 2 ≤ 2*n
  price_le : ∀ x, price (mask x) ≤ 2*s*price x
  computes : Computes run g d
  valid : ∀ x b z, ((run (b,z)).1=x ∧ (run (b,z)).2.2=zeros Coins) ↔
      b=live x ∧ Fits (mask x) (expected x) z
  correct : ∀ x b z, b=live x → Fits (mask x) (expected x) z → (run (b,z)).2.1=mask x
attribute [instance] Raw.reg Raw.finite Raw.decEq

private def takeInputs (A B C D : Type) : ((A × B × C) × D) ≃ ((A × D) × B × C) where
  toFun z := ((z.1.1,z.2),(z.1.2.1,z.1.2.2))
  invFun z := ((z.1.1,(z.2.1,z.2.2)),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem takeInputs_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (takeInputs A B C D) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩

private def putOutputs (A B C D E : Type) : ((A × B × C) × D × E) ≃ (A × (D × B) × E × C) where
  toFun z := (z.1.1,((z.2.1,z.1.2.1),(z.2.2,z.1.2.2)))
  invFun z := ((z.1,(z.2.1.2,z.2.2.2)),(z.2.1.1,z.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem putOutputs_layout (A B C D E : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg E] :
    Wiring (putOutputs A B C D E) := by
  rintro (k|((k|k)|(k|k)))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩

def Raw.next (T : Raw n g d s) (h : Computes (extend (n:=n)) (n*c) c) :
    Raw (n*2) (g+n*(c+54)) (d+c+18) (s+1) where
  Coins := T.Coins × Tokens n
  mask x := (T.mask (up x),maskLayer (up x))
  expected x := (T.expected (up x),pairs n Bool x)
  run z :=
    let v := T.run (z.1,z.2.1)
    let w := extend (v.1,z.2.2)
    (w.1,(v.2.1,w.2.1),(v.2.2,w.2.2))
  width_le := by
    have := T.width_le
    simp [Tokens,Pair,width_array]; omega
  price_le x := by
    rw [price_prod,price_layer]
    calc
      _ ≤ 2*s*price (up x) + 2*price (up x) := Nat.add_le_add_right (T.price_le _) _
      _ = 2*(s+1)*price (up x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (price_up x)
  computes := by
    have h₁ := ((T.computes.tensor (Computes.copy (Tokens n))).input
      (Wiring.assoc _ _ _).symm).output (takeInputs_layout _ _ _ _)
    have h₂ := (h.tensor (Computes.copy (T.Coins × T.Coins))).output
      (putOutputs_layout _ _ _ _ _)
    apply (h₁.seq h₂).mono
    · have := T.width_le
      simp only [Tokens,Pair,width_array,Fintype.card_fin,width_prod,width_bool]
      ring_nf; omega
    · omega
  valid x b z := by
    dsimp only
    rw [zeros_prod,Prod.mk.injEq,fits_prod]
    dsimp only
    have he := extend_valid x (T.run (b,z.1)).1 z.2
    have ht := T.valid (up x) b z.1
    rw [live_up] at ht
    rw [and_left_comm,he]
    tauto
  correct x b z h hz := by
    dsimp only
    have hb : b=live (up x) := by rwa [live_up]
    exact Prod.ext (T.correct _ _ _ hb (fits_prod.mp hz).1)
      (congrArg maskLayer ((T.valid _ _ _).mpr ⟨hb,(fits_prod.mp hz).1⟩).1)

theorem raw_exists : ∃ a c : ℕ, ∀ d : ℕ, Nonempty
    (Raw (2^d) (a+(2^d-1)*(c+54)) (a+d*(c+18)) d) := by
  obtain ⟨a,ha⟩ := Local.of_fun (fun z : Bool × Unit => ((fun _ : Fin 1 => z.1),(),()))
  obtain ⟨c,hc⟩ := extend_cost
  refine ⟨a,c,?_⟩
  intro d
  induction d with
  | zero =>
    simp only [pow_zero,Nat.zero_mul,Nat.sub_self,Nat.add_zero]
    refine ⟨⟨Unit,fun _ => (),fun _ => (),fun z => ((fun _ => z.1),(),()),
      by simp,fun _ => by simp,ha,?_,by intros; rfl⟩⟩
    intro x b z
    have h : live x = x 0 := by
      simp [live,Fin.exists_fin_one]
    rw [h]
    simp [funext_iff,Fin.forall_fin_one]
  | succ d ih =>
    obtain ⟨T⟩ := ih
    rw [pow_succ,show a+(2^d*2-1)*(c+54)=a+(2^d-1)*(c+54)+2^d*(c+54) by
      have hh : 0 < 2^d := by positivity
      rw [show 2^d*2-1=2^d-1+2^d by omega,add_mul,add_assoc],
      show a+(d+1)*(c+18)=a+d*(c+18)+c+18 by ring]
    exact ⟨T.next (hc _)⟩

end HexagonV2.Marks
