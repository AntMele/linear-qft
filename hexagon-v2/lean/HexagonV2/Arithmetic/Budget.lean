import HexagonV2.Arithmetic.Compile

/-!
# End-to-end bounds for both linear maps

For K inputs of O(q) bits and K at most 2^q the depth is O(q).
Only the last stage propagates carries through a whole word.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks HexagonV2.Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Matrix J I ℤ} {B C : ℕ}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {D : Matrix K J ℤ} {F : Matrix K I ℤ} {e p q : ℕ}
open UnitaryQFT.Batch

theorem ordinary (ha : stored E s g d) :
    Computes (encode (s:=s) E)
      (Fintype.card I*(s*10)+g+Fintype.card J*(406*s+10)) (9+d+(378*s+27)) := by
  obtain ⟨f,hf,ef⟩ := ha
  have h := (((start_cost s).rows I).seq hf).seq ((read_cost s).rows J)
  apply h.change
  intro x
  have he : readRows (fun i => start (x i)) = x := funext (fun _ => start_value _)
  exact (ef _).trans (congrArg (encode E) he)

def multiplier (C a : ℕ) := 900*(C+1)*(a+1)

theorem sizes {x y : ℕ} (h₁ : x ≤ (C+1)*n) (h₂ : y ≤ (C+1)*n)
    (hs : s ≤ 2*q) (hq : 0 < q) (hn : n ≤ 2^q) :
    x*(s*10)+C*n*s*a+y*(406*s+10) ≤ multiplier C a*n*q ∧
    9+(7*Nat.clog 2 n+2)*a+(378*s+27) ≤ multiplier C a*q := by
  have hc : Nat.clog 2 n ≤ q := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
  constructor
  · have hh : 406*s+10 ≤ 822*q := by omega
    calc
      _ ≤ (C+1)*n*(2*q*10)+C*n*(2*q)*a+(C+1)*n*(822*q) := by gcongr
      _ ≤ _ := by unfold multiplier; ring_nf; omega
  · calc
      _ ≤ 9*q+(7*q+2*q)*a+(378*(2*q)+27*q) := by gcongr <;> omega
      _ ≤ _ := by unfold multiplier; ring_nf; omega

theorem any_map (h : Program B E (C*n) (7*Nat.clog 2 n+2))
    (h₁ : Fintype.card I ≤ (C+1)*n) (h₂ : Fintype.card J ≤ (C+1)*n)
    (hs : s ≤ 2*q) (hq : 0 < q) (hn : n ≤ 2^q)
    (hc : ∀ s, Computes (plus (s:=s)) (s*k) k)
    (hb : B ≤ C) (ha : charge k ((C+1)^2) ≤ a) (hk : k ≤ a) :
    Computes (encode (s:=s) E) (multiplier C a*n*q) (multiplier C a*q) := by
  have hh : charge k ((B+1)^2) ≤ a := by
    refine le_trans ?_ ha
    unfold charge
    gcongr
  have ht := compile (s:=s) h hc hh hk inferInstance inferInstance
  have hb' := sizes (a:=a) h₁ h₂ hs hq hn
  exact (ordinary ht).mono hb'.1 hb'.2

theorem encoder_budget (C : ℕ) :
    ∃ D : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        {E : Matrix J I ℤ} {s q : ℕ}, Certificate E C → Fintype.card J ≤ C*Fintype.card I →
      s ≤ 2*q → 0 < q → Fintype.card I ≤ 2^q →
      Computes (encode (s:=s) E) (D*Fintype.card I*q) (D*q) ∧
      Computes (encode (s:=s) Eᵀ) (D*Fintype.card I*q) (D*q) := by
  obtain ⟨k,hk⟩ := plus_cost
  let a := charge k ((C+1)^2)+k
  refine ⟨multiplier C a,?_⟩
  intro I J _ _ _ _ E s q he hj hs hq hn
  obtain ⟨b,hb,hf,ht⟩ := he.both
  have hi : Fintype.card I ≤ (C+1)*Fintype.card I := Nat.le_mul_of_pos_left _ (by omega)
  have hj' : Fintype.card J ≤ (C+1)*Fintype.card I :=
    hj.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  have h₁ : charge k ((C+1)^2) ≤ a := Nat.le_add_right _ _
  have h₂ : k ≤ a := Nat.le_add_left _ _
  exact ⟨any_map hf hi hj' hs hq hn hk hb h₁ h₂,any_map ht hj' hi hs hq hn hk hb h₁ h₂⟩
end HexagonV2.Arithmetic
