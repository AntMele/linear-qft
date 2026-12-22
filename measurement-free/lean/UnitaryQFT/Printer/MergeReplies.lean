import UnitaryQFT.Printer.GatherTree
import UnitaryQFT.Drawing.Merge

/-! Recover the two endpoints and the two flags from the adjacent records. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}

theorem Packed.bool (S : Frame) : Packed S (fun _ => bitCodec) :=
  ⟨.const S 1, orderBool S⟩

theorem Packed.report (fk : FastNat S k) : Packed S (fun i => rep (k i)) :=
  (Packed.plain fk.succ).prod ((Packed.plain fk.succ).prod ((Packed.bool S).prod (Packed.bool S)))

theorem Map.emptyReport (k : S → ℕ) :
    Map S (fun i => atBit (reduce (k i)).nil) := by
  change Map S (fun i => Sum.elim (fun j : Fin (k i+1) =>
    bit ((2^(k i+1)-1 : ℕ) : Word (k i+1)) j.val)
    (Sum.elim (fun j : Fin (k i+1) => bit (0 : Word (k i+1)) j.val)
      (Sum.elim (fun _ : Unit => false) (fun _ : Unit => false))))
  apply Map.elim
  · constructor
    intro T r l j hj
    simp only [bit, ZMod.val_natCast,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
      (j _).isLt,decide_true,Bool.and_self]
    exact Fast.constant T true
  apply Map.elim
  · constructor
    intro T r l j hj
    simp only [bit,ZMod.val_zero,Nat.zero_testBit]
    exact Fast.constant T false
  exact Map.elim (Map.const _ (.constant S false)) (Map.const _ (.constant S false))

set_option maxHeartbeats 1600000 in
theorem Reduction.report (fk : FastNat S k) :
    Reduction S (fun i => reduce (k i)) (fun i => rep (k i)) (fun i => Drawing.merge (k i)) := by
  refine ⟨Packed.report fk, (FastNat.const S 20000).mul fk.succ, ?_, Map.emptyReport k⟩
  have H := fk.succ
  unfold Drawing.merge
  apply Codes.weaken
  apply Codes.both
  · apply Codes.select (orderWord _) H
    · apply Codes.earlier _ _ H
      all_goals unfold Codes Code.read; apply Plans.fromRead (orderWord _) H; sum_addresses
    all_goals unfold Codes Code.read; apply Plans.fromRead (orderWord _) H; sum_addresses
  apply Codes.both
  · apply Codes.select (orderWord _) H
    · apply Codes.earlier _ _ H
      all_goals unfold Codes Code.read; apply Plans.fromRead (orderWord _) H; sum_addresses
    all_goals unfold Codes Code.read; apply Plans.fromRead (orderWord _) H; sum_addresses
  apply Codes.both
  · apply Codes.disj
    · apply Codes.disj
      all_goals
        unfold Codes Code.read; apply Plans.fromRead (orderBool _) (.const S 1)
        constructor; intro T r l j hj
        repeat' first | exact hj | apply Fast.inl | apply Fast.inr
    apply Codes.earlier _ _ H
    all_goals unfold Codes Code.read; apply Plans.fromRead (orderWord _) H; sum_addresses
  apply Codes.disj
  all_goals
    unfold Codes Code.read
    apply Plans.fromRead (orderBool _) (.const S 1)
    constructor
    intro T r l j hj
    repeat' first | exact hj | apply Fast.inl | apply Fast.inr

end UnitaryQFT.Preprocessing.Wired.Printer
