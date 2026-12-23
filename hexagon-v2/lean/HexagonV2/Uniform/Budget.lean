import HexagonV2.Uniform.Search

/-!
# Trying successive budgets

The same coefficient bounds gates, auxiliary wires and depth.
Any accepted physical implementation suffices to prove termination.
A witness at a fixed coefficient bounds the actual output costs.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

def trial (D : TargetData A n w) (m c : ℕ) :=
  scan D m (c*(n+m)) (c*(Nat.clog 2 (n+m)+1))

def Ready (D : TargetData A n w) (m : ℕ) : Prop :=
  0 < n → ∃ c : ℕ, (trial D m c).isSome

/-- Search over all integer coefficients, beginning at zero.
The proof of termination is erased. -/
def price (D : TargetData A n w) (m : ℕ) (h : Ready D m) : ℕ :=
  if hn : 0 < n then Nat.find (h hn) else 0

def generate (D : TargetData A n w) (m : ℕ) (h : Ready D m) : Plan w :=
  (trial D m (price D m h)).getD ⟨0,[]⟩

variable {D : TargetData A n w} {c : ℕ} {ε : ℝ}

theorem first_success (h : Ready D m) (hn : 0 < n) :
    trial D m (price D m h) = some (generate D m h) := by
  have hs : (trial D m (price D m h)).isSome := by
    rw [price,dif_pos hn]
    exact Nat.find_spec (h hn)
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp hs
  rw [generate,ho]
  rfl

theorem price_le (h : Ready D m) (hn : 0 < n) (hs : (trial D m c).isSome) :
    price D m h ≤ c := by
  rw [price,dif_pos hn]
  exact Nat.find_min' (h hn) hs

variable [Reg A] [Fintype A] [DecidableEq A] {e : Pos A ≃ Fin w} {U : Sq A}

theorem trial_complete (hv : D.Valid U e) {xs : List (Gate (w+a))}
    (ha : a ≤ c*(n+m)) (hg : xs.length ≤ c*(n+m))
    (hd : Scheduled xs (c*(Nat.clog 2 (n+m)+1)))
    (hm : Meets xs e U (1/2^(m+1))) : (trial D m c).isSome := by
  apply scan_complete ha hg hd
  apply (hv.accept_iff _).mpr
  apply normTest_complete
  rw [show m+2 = m+1+1 from rfl, pow_succ _ (m+1), ← div_div]
  exact hm.joint

theorem ready (hv : D.Valid U e) {xs : List (Gate (w+a))}
    (hm : Meets xs e U (1/2^(m+1))) : Ready D m := by
  intro hn
  let c := a + xs.length
  have hg := Nat.le_mul_of_pos_right c (show 0 < n+m by omega)
  have hd := Nat.le_mul_of_pos_right c (Nat.succ_pos (Nat.clog 2 (n+m)))
  refine ⟨c,trial_complete hv ((Nat.le_add_right _ _).trans hg)
    ((Nat.le_add_left _ _).trans hg) (serial xs ((Nat.le_add_left _ _).trans hd)) hm⟩

/-- One particular output plan, including its layer boundaries. -/
structure Plan.Guarantee (o : Plan w) (n m c : ℕ) (e : Pos A ≃ Fin w)
    (U : Sq A) (ε : ℝ) : Prop where
  work : o.aux ≤ c*(n+m)
  count : o.gates.length ≤ c*(n+m)
  depth : o.layers.length ≤ c*(Nat.clog 2 (n+m)+1)
  legal : ∀ l ∈ o.layers, Legal l
  accuracy : Meets o.gates e U ε

theorem Plan.Guarantee.schedule {o : Plan w} (ho : o.Guarantee n m c e U ε) :
    Scheduled o.gates (c*(Nat.clog 2 (n+m)+1)) :=
  o.scheduled ho.legal ho.depth

theorem generated (hv : D.Valid U e) (h : Ready D m) (hn : 0 < n)
    (hs : (trial D m c).isSome) (he : 1/(2:ℝ)^m ≤ ε) :
    (generate D m h).Guarantee n m c e U ε := by
  obtain ⟨ha,hg,hd,hl,ht⟩ := scan_sound (first_success h hn)
  have hb := price_le h hn hs
  exact ⟨ha.trans (Nat.mul_le_mul_right _ hb),hg.trans (Nat.mul_le_mul_right _ hb),
    hd.trans (Nat.mul_le_mul_right _ hb),hl,(hv.sound _ ht).meets hv.iso he⟩

theorem accurate (hv : D.Valid U e) (h : Ready D m) (hn : 0 < n)
    (he : 1/(2:ℝ)^m ≤ ε) : Meets (generate D m h).gates e U ε := by
  obtain ⟨c,hc⟩ := h hn
  exact (generated hv h hn hc he).accuracy

end HexagonV2.Uniform
