import HexagonV2.Routed.Tickets

/-!
# Physical computation of the approvals

The combined receipt contains every charge mask. The approval
compares its population and a prefix count of the fresh bits with
the total amount due. The four flags form a constant-size final test.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Atoms HexagonV2.Lookup

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 2400000

private def sideArray (A : Type) : (A × A × A) ≃ (Side → A) where
  toFun z S := match S with
    | .low => z.1
    | .high => z.2.1
    | .digit => z.2.2
  invFun z := (z .low,z .high,z .digit)
  left_inv _ := rfl
  right_inv z := by funext S; cases S <;> rfl

private theorem side_layout (A : Type) [Reg A] : Wiring (sideArray A) := by
  rintro ⟨(_|_|_), i⟩
  · exact ⟨Sum.inl i,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i),fun _ => rfl⟩

private theorem all_sides {Y : Type} [Reg Y] [Fintype Y] [DecidableEq Y]
    {F : Side → A → Y} {d : ℕ} (h : ∀ S, Cost (2^p) p d (F S)) :
    Cost (2^p) p (d+(d+d)) (fun z S => F S z) := by
  have hw := ((h .low).fork ((h .high).fork (h .digit))).output (side_layout Y)
  apply hw.change
  intro z
  funext S
  cases S <;> rfl

omit [Fintype A] in
private theorem rescale {Y : Type} [Reg Y] [DecidableEq Y] {F : A → Y}
    (h : Computes F (b*(B*2^p)) (b*p)) : Cost (2^p) p (b*(B+1)) F := by
  apply Cost.of_comp h
  · rw [mul_assoc b (B+1), add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))

theorem receipts_cost (s c r e B a f : ℕ) (hf : FieldCost f) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    Cost (2^p) p C (fun z => dueWord q (records T R K L z)) ∧
    Cost (2^p) p C (receipts T R K L q) := by
  obtain ⟨d,hd⟩ := draw_costs s c r e B a f hf
  obtain ⟨b,hb⟩ := amount_cost hf
  let d₁ := d+10*(d+1)
  let d₂ := d₁+10*(d₁+1)
  let τ := d+e*(2*B+3)
  let w := d+b*(B+1)
  let C := d+d₂+w+d₂+d₁+(τ+(τ+τ))
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L
  have hs := Z.power_scale
  have H := hd (by unfold C at hp; omega) Z T R K L
  obtain ⟨hm,hl⟩ := hb Z
  have hw := H.inputs.seq (rescale hm)
  have hy := H.inputs.seq (rescale hl)
  let F (S : Side) (z : Bits T R K L) := L.charge (ticket T R K L q S z)
  have ht := all_sides (F:=F) (fun S => (H.questions S).seq (Z.lookup_charge L))
  have hk := ((H.route.snd hs).snd hs).fork ((H.order.snd hs).fork ht)
  have hc := ((H.start.snd hs).snd hs).fork (hy.fork hk)
  exact ⟨hw.mono (by change w ≤ C; unfold C; omega), hc.mono
    (by change d₂+(w+(d₂+(d₁+(τ+(τ+τ))))) ≤ C; unfold C; omega)⟩

theorem approval_cost (s c r e B a f : ℕ) (hf : FieldCost f) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    Cost (2^p) p C (approve T R K L q) := by
  obtain ⟨d,hd⟩ := draw_costs s c r e B a f hf
  obtain ⟨u,hu⟩ := receipts_cost s c r e B a f hf
  obtain ⟨M,hM⟩ := register_size s c r e B a
  obtain ⟨j,hj⟩ := Pay.approve_cost
  let C := M + u + (u+d) + j*(M+17)
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L
  have H := hd (by unfold C at hp; omega) Z T R K L
  obtain ⟨hv,hr⟩ := hu (by unfold C at hp; omega) Z T R K L
  obtain ⟨_,he,hw⟩ := hM (by unfold C at hp; omega) Z T R K L
  letI : DecidableEq (Masks T R K L) := inferInstance
  letI : Fintype (Masks T R K L) := inferInstance
  have ha := hj (Masks T R K L) he
  have hh : Cost (2^p) p (j*(M+17))
      (Pay.approve (A:=Masks T R K L) (s:=8*p) (n:=8*2^p)) := by
    apply Cost.of_comp ha
    · rw [mul_assoc j, add_mul]
      exact Nat.mul_le_mul_left j (by have := Nat.lt_two_pow_self (n:=p); omega)
    · rw [mul_assoc j, add_mul]
      exact Nat.mul_le_mul_left j (by have := Z.large; omega)
  exact ((hv.fork (hr.fork H.fresh)).seq hh).mono (by unfold C; omega)

theorem valid_cost (s c r e B a f : ℕ) (hf : FieldCost f) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    Computes (validDraw T R K L q) (C*2^p) (C*p) ∧
    Computes (records T R K L) (C*2^p) (C*p) := by
  obtain ⟨d,hd⟩ := draw_costs s c r e B a f hf
  obtain ⟨v,hv⟩ := approval_cost s c r e B a f hf
  obtain ⟨j,hj⟩ := Local.of_fun
    (fun z : Bool × Bool × Bool × Bool => z.1 && z.2.1 && z.2.2.1 && z.2.2.2)
  let d₁ := d+10*(d+1)
  let d₂ := d₁+10*(d₁+1)
  let C := d+d₂+d₂+d₁+v+j
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L
  have hs := Z.power_scale
  have H := hd (by unfold C at hp; omega) Z T R K L
  have ha := hv (by unfold C at hp; omega) Z T R K L
  have h₁ := (H.start.snd hs).fst hs
  have h₂ := (H.route.snd hs).fst hs
  have h₃ := H.order.fst hs
  have h := (h₁.fork (h₂.fork (h₃.fork ha))).seq (Cost.single hs hj)
  exact ⟨(h.mono (by change d₂+(d₂+(d₁+v))+j ≤ C; unfold C; omega)).comp,
    (H.inputs.mono (by unfold C; omega)).comp⟩

end HexagonV2.Ports
