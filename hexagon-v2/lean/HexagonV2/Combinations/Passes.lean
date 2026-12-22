import HexagonV2.Combinations.Circuit
import HexagonV2.Combinations.Law

/-!
# Acceptance of a pair of diagonal entries

We treat the validity of the draw, the three data-bit tests and
the final comparison separately.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}

open HexagonV2.Lookup HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)
  (F : ∀ S, Bank S p q t g m D u b)


variable {d₀ : T.Coins} {y : Transport.Degrees m p}
  {z : Trial n h p} {v₀ : Extra R K L} {pay : Pay.Coins (8*2^p)}

def supply (S : Side) (α β : Correction.Data q g) :=
  match S with
  | .low | .digit => α
  | .high => β

def passes (α β : Correction.Data q g) (bits : Bits T R K L) :=
  inputTest T R K L F (α,bits) = true ∧ test T R K L F .high (β,bits) = true

theorem passes_iff (α β : Correction.Data q g) (b : Bits T R K L) :
    passes T R K L F α β b ↔
      (T.run b.1).2.1 = true ∧
      (heads R h ((T.run b.1).1,b.2.2.1.1)).2.1 = true ∧
      (sorted T R K L b).1 = true ∧
      (∀ S, test T R K L F S (supply S α β,b) = true) ∧
      approve T R K L q b = true := by
  simp only [passes,inputTest,validDraw,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨ht,hh⟩,hs⟩,hp⟩,hl⟩,hd⟩,ho⟩
    exact ⟨ht,hh,hs,(by intro S; cases S <;> first | exact hl | exact ho | exact hd),hp⟩
  · rintro ⟨ht,hh,hs,hr,hp⟩
    exact ⟨⟨⟨⟨⟨⟨ht,hh⟩,hs⟩,hp⟩,hr .low⟩,hr .digit⟩,hr .high⟩

theorem pair_value (α β : Correction.Data q g) (b : Bits T R K L) :
    before T R K L F (α,b) * after T R K L F (β,b) =
      if passes T R K L F α β b then dots q t g D (records T R K L b) else 0 := by
  unfold before after passes
  split_ifs <;> simp_all

def inPlace (b : Bits T R K L) :=
  Fits (R.mask (need h (T.run b.1).1)) (R.expected (need h (T.run b.1).1)) b.2.2.1.1

theorem decoded (b : Bits T R K L)
    (ht : total (need h (T.run b.1).1) ≤ 2^k) (hf : inPlace T R K L b) :
    records T R K L b = book R (T.run b.1).1 b.2.1 := by
  unfold records
  rw [heads_correct R h (T.run b.1).1.1 (T.run b.1).1.2 b.2.2.1.1 ht hf]
  rfl

theorem delivered (S : Side) (α : Correction.Data q g) (bits : Bits T R K L)
    (ht : total (need h (T.run bits.1).1) ≤ 2^k) (hf : inPlace T R K L bits) :
    deliver T R K L F S (α,bits) =
      tables (path R h (T.run bits.1).1) ((F S).make α) := by
  exact Prod.ext (payload_correct R h _ _ _ _ _ ht hf) rfl

theorem read_one (S : Side) (α : Correction.Data q g) (bits : Bits T R K L)
    (hm : m ≤ 2^p) (ht : total (need h (T.run bits.1).1) ≤ 2^k)
    (hf : inPlace T R K L bits) (hr : regular q t g D (records T R K L bits)) :
    test T R K L F S (α,bits) = true ↔
      globals (questions S q D u (records T R K L bits)) ≤ 2^k ∧
      Fits (charged L q (records T R K L bits) S) (targets L q (records T R K L bits) S)
        (bits.2.2.1.2.2 S) ∧ result S α (records T R K L bits) := by
  have he := decoded T R K L bits ht hf
  rw [he] at hr
  unfold test ticket
  rw [delivered T R K L F S α bits ht hf]
  simp only [he,L.valid]
  exact and_congr_right' (and_congr_right'
    (reads_table (F S) α _ _ _ _ hm hr))

theorem read_all (α β : Correction.Data q g) (bits : Bits T R K L)
    (hm : m ≤ 2^p) (ht : total (need h (T.run bits.1).1) ≤ 2^k)
    (hf : inPlace T R K L bits) (hr : regular q t g D (records T R K L bits)) :
    (∀ S, test T R K L F S (supply S α β,bits) = true) ↔
      within q D k u (records T R K L bits) ∧
      Fits (charged L q (records T R K L bits)) (targets L q (records T R K L bits))
        bits.2.2.1.2.2 ∧ clean t D α β (records T R K L bits) := by
  simp only [fits_array, read_one T R K L F _ _ bits hm ht hf hr]
  constructor
  · intro j
    exact ⟨fun S => (j S).1,fun S => (j S).2.1,hr,
      (j .low).2.2,(j .digit).2.2,(j .high).2.2⟩
  · rintro ⟨hw,hh,_,hl,hd,ho⟩ S
    refine ⟨hw S,hh S,?_⟩
    cases S
    · exact hl
    · exact ho
    · exact hd

theorem unpack (q : ℕ) (b : Bits T R K L) :
    Fits (extraMask R K L q (T.run b.1).1 b.2.1)
      (extraTarget R K L q (T.run b.1).1 b.2.1) b.2.2.1 ↔
    inPlace T R K L b ∧
    Fits (K.mask (book R (T.run b.1).1 b.2.1).1)
      (K.expected ((book R (T.run b.1).1 b.2.1).1,b.2.1.2)) b.2.2.1.2.1 ∧
    Fits (charged L q (book R (T.run b.1).1 b.2.1))
      (targets L q (book R (T.run b.1).1 b.2.1)) b.2.2.1.2.2 := by
  rw [extraMask,extraTarget,fits_prod,fits_prod]
  rfl

end HexagonV2.Ports
