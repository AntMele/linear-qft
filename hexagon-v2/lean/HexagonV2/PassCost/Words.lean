import HexagonV2.PassCost.Pass

/-!
# Preparing and shifting whole lists

We state the bounds for lists of K words with at most 2q bits.
Preparations have their own work registers and run in parallel.
-/

noncomputable section
namespace HexagonV2.PassCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

open HexagonV2.CheckCost HexagonV2.Boost
variable {A R W X : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype R] [DecidableEq R] [Reg R] [Fintype W] [DecidableEq W] [Reg W]
  [Fintype X] [DecidableEq X] [Reg X] {n l u v w : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem row_add (I : Type) [Fintype I] [DecidableEq I] (hs : s ≤ 2*q) (hq : 0 < q) :
    Chosen (fun x : ListWord I s => perm (Equiv.addRight x))
      (800*(Fintype.card I*q)) (800*q) := by
  rw [← mul_assoc,mul_comm 800, mul_assoc]
  apply (Chosen.classicalOp (f:=fun x : ListWord I s => Equiv.addRight x) (add_rows I s)).mono
  · exact Nat.mul_le_mul_left _ (by omega)
  · omega

theorem row_sub (I : Type) [Fintype I] [DecidableEq I] (hs : s ≤ 2*q) (hq : 0 < q) :
    Chosen (fun x : ListWord I s => Twice.shift x)
      (5600*(Fintype.card I*q)) (5600*q) := by
  have hh := (sub_rows I s).change
    (r:=fun z : ListWord I s × ListWord I s => (z.1,Equiv.addRight (-z.1) z.2))
    (fun z => Prod.ext rfl (sub_eq_add_neg _ _))
  apply (Chosen.classicalOp (f:=fun x : ListWord I s => Equiv.addRight (-x)) hh).mono
  · rw [← mul_assoc,mul_comm 7,mul_assoc,← mul_assoc 5600,mul_comm 5600,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · omega

theorem plus_words (I : Type) [Fintype I] [DecidableEq I] (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (plusWords I s) (18*(Fintype.card I*q)) (18*q) := by
  apply ((word_hadamards s).copies I).mono
  · rw [← mul_assoc 18,mul_comm 18,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · omega

theorem packs (I A R : Type) [Fintype I] [DecidableEq I] [Reg A] [Reg R] :
    Wiring (Twice.pack I A R) := by
  rintro ⟨i,(u|u)⟩
  · exact ⟨Sum.inl (i,u),fun _ => rfl⟩
  · exact ⟨Sum.inr (i,u),fun _ => rfl⟩

theorem copies (I : Type) [Fintype I] [DecidableEq I] {U : Sq (A × R)} (hu : Builds U (k*q) (k*q)) :
    Builds (Twice.copies I U) (k*(Fintype.card I*q)) (k*q) := by
  rw [mul_left_comm k]
  exact (hu.copies I).reorder (packs _ _ _)

theorem prepare {V : Sq (ListWord I s × R)}
    (h : Builds V (C*(Fintype.card I*q)) (C*q)) (hs : s ≤ 2*q) (hq : 0 < q) :
    Chosen (fun x => Twice.prepare V x) ((800+C)*(Fintype.card I*q)) ((800+C)*q) := by
  rw [add_mul,add_mul]
  exact ((row_add I hs hq).left R).seq (Chosen.fixed _ h)

theorem words_zero (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    zeros (ListWord I s) = 0 := by
  change zeros (I → Word s) = _
  rw [zeros_array,zeros_word]
  rfl

end HexagonV2.PassCost
