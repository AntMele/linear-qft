import HexagonV2.Factorial.Accepted

/-!
# Independent draws from the active slots

Permuting the physical samples leaves their average unchanged. After
this permutation every group receives its own independent samples,
and averaging the complement of the selected slots has no effect.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open HexagonV2.Transport
variable {H : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {A B I V : Type} [Fintype A] [Fintype I] [Fintype V] [Fintype B]
  [DecidableEq I] [DecidableEq V]

theorem avg_embedding [Nonempty A] (e : I ↪ V) (f : (I → A) → ℂ) :
    avg (fun z : V → A => f fun i => z (e i)) = avg f := by
  let W := (Set.range e)ᶜ
  let a : I ⊕ W ≃ V :=
    (Equiv.sumCongr e.toEquivRange (Equiv.refl W)).trans (Equiv.Set.sumCompl (Set.range e))
  let b := (Equiv.arrowCongr a.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow I W A)
  rw [avg_equiv b (fun z => f fun i => z (e i)) (fun z => f z.1) (fun _ => rfl), avg_pairs]
  simp only [avg_constant]

theorem avg_product (f : A → ℂ) (r : B → ℂ) :
    avg (fun z : A × B => f z.1 * r z.2) = avg f * avg r := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    div_mul_div_comm]

theorem avg_groups [Nonempty A] (C : Coverage H u addr) (f : ∀ i, (Fin (u i).val → A) → ℂ) :
    avg (fun z : Fin n × Fin H → A => ∏ i, f i fun a => z (C.read i a)) =
      ∏ i, avg (f i) := by
  let e := Equiv.piCurry (fun i (a : Fin (u i).val) => A)
  let r := fun z : (Σ i : Fin g, Fin (u i).val) → A => ∏ i, f i ((e z) i)
  exact (avg_embedding C.embedding r).trans
    ((avg_equiv e r (fun z => ∏ i, f i (z i)) (fun _ => rfl)).trans (Lottery.avg_prod f))

def keyTest (z : Fin k → Word (5*p)) : ℂ :=
  if StrictMono (fun a => (z a).val) then 1 else 0

def fillerTest (j : ℕ) (v : Fin k → Word p × Word p) : ℂ :=
  if valid j (fun a => (v a).1) ∧ passes (fun a => (v a).1) (fun a => (v a).2) then 1 else 0

theorem avg_fillerTest (p j k : ℕ) :
    avg (fillerTest (p:=p) (k:=k) j) = series p j k * 2^(3*p*k) := by
  let e := HexagonV2.Physical.splitRows (Fin k) (Word p) (Word p)
  let f (z : (Fin k → Word p) × (Fin k → Word p)) : ℂ :=
    if valid j z.1 ∧ passes z.1 z.2 then 1 else 0
  rw [avg_equiv e (fillerTest j) f (fun _ => rfl), avg_pairs]
  have he (s : Fin k → Word p) : avg (fun z => f (s,z)) =
      (if valid j s then trial p s else 0) * 2^(4*p*k) := by
    by_cases h : valid j s
    · simp [f, h, trial]
    · simp [f, h, avg_constant]
  simp_rw [he]
  rw [avg, ← sum_mul, series]
  simp only [Fintype.card_fun, Fintype.card_fin, Word, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 4*p*k = 3*p*k + p*k by ring, pow_add, pow_mul _ p k,
    ← mul_assoc, mul_div_cancel_right₀ _ (by exact pow_ne_zero k (pow_ne_zero p (by norm_num)))]

end HexagonV2.Factorial
