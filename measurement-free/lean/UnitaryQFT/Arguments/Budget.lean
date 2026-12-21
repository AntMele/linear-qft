import UnitaryQFT.Arguments.Negative

/-! Count the size of a plan in multiples of the word length plus one. The extra bit also covers arrays of Boolean selectors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s b n m l : ℕ}

structure Valid (s : ℕ) (p : Plan A B) (f : A → B) (n : ℕ) : Prop where
  computes : p.Computes f
  cost : p.Cost (n*(s+1))

variable {p : Plan A B} {q : Plan A D} {t : Plan B D} {f : A → B} {g : A → D} {h : B → D}

theorem Valid.mono (hp : Valid s p f n) (hn : n ≤ m) : Valid s p f m :=
  ⟨hp.computes,hp.cost.mono (Nat.mul_le_mul_right _ hn)⟩

theorem Valid.congr (hp : Valid s p f n) {v : A → B} (he : ∀ x, f x = v x) : Valid s p v n :=
  funext he ▸ hp

variable [Fintype A] [Fintype B] [Fintype D]

theorem Valid.pair (hp : Valid s p f n) (hq : Valid s q g m) :
    Valid s (p.pair q) (fun x => (f x,g x)) (n+m) :=
  ⟨hp.computes.pair hq.computes,(hp.cost.pair hq.cost).mono (by rw [add_mul])⟩

theorem Valid.chain (hp : Valid s p f n) (ht : Valid s t h m)
    (e : Pos B ≃ Fin b) (hb : b ≤ l*(s+1)) :
    Valid s (p.chain e t) (fun x => h (f x)) (l+n+m) := by
  refine ⟨hp.computes.chain ht.computes _,(hp.cost.chain ht.cost _).mono ?_⟩
  rw [add_mul,add_mul]
  omega

theorem Valid.next (hp : Valid s p f n) (ht : Valid s t h m)
    (e : Pos B ≃ Fin (l*s)) :
    Valid s (p.chain e t) (fun x => h (f x)) (l+n+m) :=
  hp.chain ht e (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem copied {r : Read A B} (hr : Reads r f) (e : Pos B ≃ Fin (l*s)) :
    Valid s (Plan.fromRead e r) f (6*l) :=
  ⟨Plan.read_has hr e,(Plan.read_cost e r).mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

variable {X : Matrix J I ℤ} {c : Net I J}

theorem direct (hc : c.Prints X n) (s : ℕ) :
    Valid s (c.go s) (applyWords X) (133*n) :=
  ⟨hc.direct s,(hc.first s).mono (by unfold Net.fee; nlinarith)⟩

theorem back (hc : c.Prints X n) (s : ℕ) :
    Valid s (c.back s) (applyWords Xᵀ) (133*n) :=
  ⟨hc.transpose s,(hc.second s).mono (by unfold Net.fee; nlinarith)⟩

def sumPlan (e : Index I) (s : ℕ) (p q : Plan A (V I s)) : Plan A (V I s) :=
  (p.pair q).chain (joinOrder (e.bits s) (e.bits s)) (arrayPlus s e)

theorem Valid.add {p q : Plan A (V I s)} {x y : A → V I s}
    (hp : Valid s p x n) (hq : Valid s q y m) (e : Index I) :
    Valid s (sumPlan e s p q) (fun z => x z + y z) (n+m+268*e.count) := by
  have hh := hp.pair hq
  exact ⟨hh.computes.chain (plus_has s e) _,
    (hh.cost.chain (plus_cost s e) (joinOrder (e.bits s) (e.bits s))).mono (by nlinarith)⟩

def negPlan (e : Index I) (s : ℕ) (p : Plan A (V I s)) : Plan A (V I s) :=
  p.chain (e.bits s) (negRows e s)

theorem Valid.neg {p : Plan A (V I s)} {x : A → V I s}
    (hp : Valid s p x n) (e : Index I) :
    Valid s (negPlan e s p) (fun z => -x z) (n+602*e.count) :=
  ⟨hp.computes.chain (negRows_has e s) _,
    (hp.cost.chain (negRows_cost e s) (e.bits s)).mono (by nlinarith)⟩

end Arguments

end UnitaryQFT.Preprocessing.Wired
