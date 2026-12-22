import HexagonV2.Ports.Banks
import HexagonV2.Arrange.Endpoints
import HexagonV2.Physical.Constants

/-!
# Matching a set of source wires with destination wires

An injective assignment at either end of each edge specifies a partial
matching. Completing it to a permutation lets the table circuit leave
all unused positions unspecified. No workspace is charged for handling
individual addresses.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem matched {A B I : Type} [Reg A] [Reg B] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (src : I → Pos A) (dst : I → Pos B)
    (hs : Function.Injective src) (hd : Function.Injective dst) :
    ∃ f : A → B, Computes f (10*width B) 9 ∧
      ∀ (x : A) (i : I), atBit (f x) (dst i) = atBit x (src i) := by
  letI : Fintype I := Fintype.ofInjective src hs
  let e : I ↪ Pos (A × B) := ⟨Sum.inr ∘ dst, Sum.inr_injective.comp hd⟩
  let r : I ↪ Pos (A × B) := ⟨Sum.inl ∘ src, Sum.inl_injective.comp hs⟩
  obtain ⟨π,hπ⟩ := extend_pos e r
  let j : Pos B ↪ Pos (A × B) := ⟨π ∘ Sum.inr, π.injective.comp Sum.inr_injective⟩
  let f (x : A) : B := Reg.enc.symm fun b => atBit (x,zeros B) (j b)
  have he (x : A) (b : Pos B) : atBit (f x) b = atBit (x,zeros B) (j b) := by
    unfold f atBit
    rw [Equiv.apply_symm_apply]
  refine ⟨f,Pick.compute ⟨j,he⟩,fun x i => ?_⟩
  rw [he,show j (dst i) = r i from hπ i]
  rfl

abbrev Table (m D u : ℕ) := Lookup.Data m (D+2) u

theorem yes_local {a : Label p} {S : Side} (i : Fin m) (hi : i.val < 2^p)
    (hf : far S D i.val a = false) {b : Fin (2^(D+2))}
    (he : here S q D i.val a = b.val) (z : Table m D u) :
    yes (request S q D u true (i.val:Word p) a) (z.1 i) z.2 ↔
      atBit z (Sum.inl (i,b)) = true := by
  simp only [yes, request, ZMod.val_natCast_of_lt hi, hf, Bool.false_eq_true, if_false,
    he, ZMod.val_natCast_of_lt b.isLt]
  rfl

theorem yes_global {a : Label p} {S : Side} (i : Fin m) (hi : i.val < 2^p)
    (hf : far S D i.val a = true) {b : Fin (2^u)}
    (he : there S a = b.val) (z : Table m D u) :
    yes (request S q D u true (i.val:Word p) a) (z.1 i) z.2 ↔
      atBit z (Sum.inr b) = true := by
  simp only [yes, request, ZMod.val_natCast_of_lt hi, hf, if_true,
    he, ZMod.val_natCast_of_lt b.isLt]
  rfl

end HexagonV2.Banks
