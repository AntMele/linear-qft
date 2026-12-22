import HexagonV2.Arithmetic.Threshold

/-!
# Equality and zero tests on arbitrary quantum registers
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks

def Tester (C : ℕ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (t : ℕ),
      Computes (fun x : I → Bool => decide (count x ≤ t))
        (C*(Fintype.card I+1)) (C*(Nat.clog 2 (Fintype.card I)+1))

variable {C : ℕ} {A : Type} [Reg A] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem clear_iff (z : A) : count (Reg.enc z) ≤ 0 ↔ z = zeros A := by
  constructor
  · intro h
    apply bit_ext
    intro i
    rw [at_zero]
    by_contra hn
    have hh : i ∈ univ.filter (fun j => Reg.enc z j = true) :=
      mem_filter.mpr ⟨mem_univ i,Bool.eq_true_of_not_eq_false hn⟩
    exact (Nat.not_lt_of_ge h) (Finset.card_pos.mpr ⟨_,hh⟩)
  · rintro rfl
    simp [count,zeros]

theorem clear_cost (hc : Tester C) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun x : A => decide (x = zeros A)) (C*(width A+1))
      (C*(Nat.clog 2 (width A)+1)) := by
  exact ((hc (Pos A) 0).input (bits_layout A)).change (fun x => by simp only [clear_iff])

omit [Fintype A] [DecidableEq A] in
theorem unequal_iff (x y : A) : xorSubset univ y x = zeros A ↔ y = x := by
  constructor
  · intro h
    apply bit_ext
    intro i
    have he := congrArg (fun z => atBit z i) h
    simp at he
    exact he
  · rintro rfl
    exact xorSubset_again _

theorem unequal_cost (hc : Tester C) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun z : A × A => decide (z.2 ≠ z.1))
      ((C+45)*(width A+1)) ((C+45)*(Nat.clog 2 (width A)+1)) := by
  have hh := (((compute_move (duplicate A)).seq ((clear_cost hc A).onSecond A)).seq negate)
  apply (hh.mono (by simp only [width_prod]; ring_nf; omega) (by ring_nf; omega)).change
  intro z
  simp [HexagonV2.Physical.toggle,unequal_iff]

theorem marked_cost (hc : Tester C) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun z : A => !decide (z = zeros A))
      ((C+18)*(width A+1)) ((C+18)*(Nat.clog 2 (width A)+1)) :=
  ((clear_cost hc A).seq negate).mono (by ring_nf; omega) (by ring_nf; omega)

end HexagonV2.Arithmetic
