import UnitaryQFT.Encoding.SparseDraw

/-! Exact normalization of the signed average. The value function may
include signs, additional averages and local amplitudes. Rejected seeds
are assigned amplitude zero. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {a n k m : ℕ}

theorem key_mass (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    {x : Key a n k} (hx : x ∈ valid) (hw : weight x + 2 ≤ h x) (hm : h x ≤ m) :
    (∑ u : Seed a n k m, if draw valid h u = some (some x) then (1:ℂ) else 0) =
      (2:ℂ)^budget a n k m * (3/4) / 2^h x := by
  have ha : active x.2 ≤ n := by
    exact (card_filter_le _ _).trans (by simp)
  have he : k*(n-active x.2) + (m-(h x-weight x)) + h x + 2 = budget a n k m := by
    have hu := Nat.mul_le_mul_left k ha
    rw [Nat.mul_sub,budget,add_mul,one_mul]
    unfold weight at *
    omega
  have hh := congrArg (Nat.cast : ℕ → ℂ) (key_count valid h hx hw hm)
  push_cast at hh
  rw [hh,← he,pow_add,pow_add,pow_add]
  field_simp
  ring

theorem main_mass (valid : Finset (Key a n k)) (h : Key a n k → ℕ) (m : ℕ) :
    (∑ u : Seed a n k m, if draw valid h u = some none then (1:ℂ) else 0) =
      (2:ℂ)^budget a n k m * (3/4) := by
  have hh := congrArg (Nat.cast : ℕ → ℂ) (main_count valid h m)
  push_cast at hh
  rw [hh,show budget a n k m = 2+(a+(1+k)*n+m) by unfold budget; omega,pow_add]
  ring

def value {T : Type} (V : T → ℂ) (d : Option T) :=
  match d with
  | none => 0
  | some x => V x

def weighted (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (V : Option (Key a n k) → ℂ) :=
  (3/4:ℂ) * (V none + ∑ x ∈ valid, V (some x) / 2^h x)

theorem sparse_sum (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (hw : ∀ x ∈ valid, weight x + 2 ≤ h x ∧ h x ≤ m)
    (V : Option (Key a n k) → ℂ) :
    ∑ u : Seed a n k m, value V (draw valid h u) =
      (2:ℂ)^budget a n k m * weighted valid h V := by
  have he (u : Seed a n k m) :
      value V (draw valid h u) =
        (if draw valid h u = some none then (1:ℂ) else 0) * V none +
        ∑ x ∈ valid, (if draw valid h u = some (some x) then (1:ℂ) else 0) * V (some x) := by
    cases hu : draw valid h u with
    | none => simp [value]
    | some y =>
      cases y with
      | none => simp [value]
      | some x =>
        have hx := draw_valid _ _ _ hu
        simp [value,ite_mul,hx]
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,main_mass,sum_comm]
  unfold weighted
  rw [← mul_assoc,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [← sum_mul,key_mass valid h hx (hw x hx).1 (hw x hx).2]
  ring

theorem sparse_mean (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (hw : ∀ x ∈ valid, weight x + 2 ≤ h x ∧ h x ≤ m)
    (V : Option (Key a n k) → ℂ) :
    (∑ u : Seed a n k m, value V (draw valid h u)) / Fintype.card (Seed a n k m) =
      (3/4:ℂ) * (V none + ∑ x ∈ valid, V (some x) / 2^h x) := by
  rw [sparse_sum valid h hw,seed_card,weighted]
  push_cast
  field_simp

end UnitaryQFT.Encoding.Sparse
