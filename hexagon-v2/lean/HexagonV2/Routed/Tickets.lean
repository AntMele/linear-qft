import HexagonV2.Routed.Scale

/-!
# Preparing the record test and each lookup ticket

All tickets use the same path and the same proposed labels. Each one
also reads its own group of random bits.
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

private theorem side_pick (A : Type) [Reg A] (S : Side) :
    Pick (fun z : Side → A => z S) :=
  ⟨⟨fun i => Sum.inl (S,i),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩,fun _ _ => rfl⟩

private theorem one_side {Y : Type} [Reg Y] [Fintype Y] [DecidableEq Y]
    {F : A → Side → Y} {d : ℕ}
    (h : Cost (2^p) p d F) (hp : Scale (2^p) p) (S : Side) :
    Cost (2^p) p (d+10*(d+1)) (fun z => F z S) := by
  have hw := h.width_le
  rw [width_array,show Fintype.card Side = 3 by decide] at hw
  exact h.seq (Cost.pick hp (side_pick Y S) (c:=d) (by omega))

structure DrawCosts (T : HexagonV2.Degrees.Sampler m p a)
    (R : Replicator m n p k c) (K : Checker n p (2^h) r)
    (L : BatchReader n h k (D+2) u e) (q C : ℕ) : Prop where
  start : Cost (2^p) p C (fun z : Bits T R K L => T.run z.1)
  route : Cost (2^p) p C (fun z : Bits T R K L =>
    heads R h ((T.run z.1).1, z.2.2.1.1))
  inputs : Cost (2^p) p C (records T R K L)
  order : Cost (2^p) p C (sorted T R K L)
  questions : ∀ S, Cost (2^p) p C (ticket T R K L q S)
  fresh : Cost (2^p) p C (fun z : Bits T R K L => z.2.2.2)

private abbrev project (d : ℕ) := d+10*(d+1)

theorem draw_costs (s c r e B a f : ℕ) (hf : FieldCost f) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    DrawCosts T R K L q C := by
  obtain ⟨M,hM⟩ := register_size s c r e B a
  obtain ⟨b,hb⟩ := heads_cost c
  let d := project (project (project (10*(M+1))))
  let d₁ := project d
  let d₂ := project d₁
  let d₃ := project d₂
  let C₁ := project (2*a) + d₁ + b*(B+2)
  let C₂ := project C₁ + d
  let C₃ := project C₂ + d + d₂ + r*(2*B+2)
  let C₄ := C₂ + f*(2*B+4) + d₃
  let C := M + 2*a + C₁ + C₂ + C₃ + C₄ + d
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L
  have hs := Z.power_scale
  have hw := (hM (by unfold C at hp; omega) Z T R K L).1
  have hz := Cost.copy hs hw
  have hd := (Z.sampler_cost T).onFirst
    (Trial (2^s*2^Z.k) Z.h p × Extra R K L × Pay.Coins (8*2^p))
  have hv := hz.snd hs
  have hm := (hv.snd hs).fst hs
  have hy := ((hd.fst hs).fork (hm.fst hs)).seq (Z.heads_estimate hb R)
  have hrec : Cost (2^p) p C₂ (records T R K L) :=
    (hy.fst hs).fork ((hv.fst hs).fst hs)
  have hsort : Cost (2^p) p C₃ (sorted T R K L) :=
    (((hrec.fst hs).fork ((hv.fst hs).snd hs)).fork ((hm.snd hs).fst hs)).seq
      (Z.checker_cost K)
  have ht (S : Side) : Cost (2^p) p C₄ (ticket T R K L q S) :=
    (hrec.seq (Z.questions_cost hf S)).fork (one_side ((hm.snd hs).snd hs) hs S)
  have hfresh : Cost (2^p) p d (fun z : Bits T R K L => z.2.2.2) := (hv.snd hs).snd hs
  exact ⟨hd.mono (by unfold C; omega), hy.mono (by change C₁ ≤ C; unfold C; omega),
    hrec.mono (by unfold C; omega), hsort.mono (by unfold C; omega),
    fun S => (ht S).mono (by unfold C; omega), hfresh.mono (by unfold C; omega)⟩

theorem tickets_cost (s c r e B a f : ℕ) (hf : FieldCost f) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    ∀ S, Computes (ticket T R K L q S) (C*2^p) (C*p) := by
  obtain ⟨C,hC⟩ := draw_costs s c r e B a f hf
  exact ⟨C, fun hp Z T R K L S => (hC hp Z T R K L).questions S⟩

end HexagonV2.Ports
