import HexagonV2.Combinations.Passes

/-!
# Checking the proposed route

Under the first bank's success flag the chosen degrees obey
both cutoffs. The route and the remaining flags can therefore
be characterized by a single set of prescribed bits.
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


def accepted (t : ℕ) (α β : Correction.Data q g) (bits : Bits T R K L) :=
  good R t D α β (T.run bits.1).1 bits.2.1 ∧
  within q D k u (book R (T.run bits.1).1 bits.2.1) ∧
  Fits (extraMask R K L q (T.run bits.1).1 bits.2.1)
    (extraTarget R K L q (T.run bits.1).1 bits.2.1) bits.2.2.1

def checks (α β : Correction.Data q g) (bits : Bits T R K L) :=
  regular q t g D (records T R K L bits) ∧
  (sorted T R K L bits).1 = true ∧
  ∀ S, test T R K L F S (supply S α β,bits) = true

theorem checked (α β : Correction.Data q g) (bits : Bits T R K L)
    (hm : m ≤ 2^p) (ht : total (need h (T.run bits.1).1) ≤ 2^k)
    (hs : Sized (2^h) (T.run bits.1).1.1 (T.run bits.1).1.2 (need h (T.run bits.1).1))
    (hf : inPlace T R K L bits) :
    checks T R K L F α β bits ↔ accepted T R K L t α β bits := by
  let y := (T.run bits.1).1
  have he := decoded T R K L bits ht hf
  have hk : (sorted T R K L bits).1 = true ↔
      Fits (K.mask (book R y bits.2.1).1)
        (K.expected ((book R y bits.2.1).1,bits.2.1.2)) bits.2.2.1.2.1 ∧
      works y.1 y.2 (path R h y) bits.2.1.2 := by
    rw [sorted,he]
    exact K.valid y.1 y.2 (need h y) (path R h y) _ _ hm (R.requested _ ht) hs
  rw [checks,accepted,unpack,hk]
  constructor
  · rintro ⟨hr,⟨hs₁,hs₂⟩,hread⟩
    obtain ⟨hw,hl,hk⟩ := (read_all T R K L F α β bits hm ht hf hr).mp hread
    rw [he] at hw hl hk
    exact ⟨⟨hk,hs₂⟩,hw,hf,hs₁,hl⟩
  · rintro ⟨⟨hc,hs₂⟩,hw,_,hs₁,hl⟩
    change clean t D α β (book R (T.run bits.1).1 bits.2.1) at hc
    rw [← he] at hc hw hl
    exact ⟨hc.1,⟨hs₁,hs₂⟩,(read_all T R K L F α β bits hm ht hf hc.1).mpr ⟨hw,hl,hc⟩⟩

theorem sampled (b : T.Coins) (hs : (T.run b).2.1 = true) :
    active (T.run b).1.1 (T.run b).1.2 ∧ (T.run b).2.2 = T.mask (T.run b).1 := by
  obtain ⟨ha,hf⟩ := (T.valid (T.run b).1 b).mp ⟨hs,rfl⟩
  exact ⟨ha,congrArg (fun z => z.2.2) (T.correct _ b ha hf)⟩

theorem marked (α β : Correction.Data q g) (bits : Bits T R K L)
    (hs : (T.run bits.1).2.1 = true)
    (ht : total (need h (T.run bits.1).1) ≤ 2^k)
    (ha : accepted T R K L t α β bits) :
    receipts T R K L q bits =
      (T.mask (T.run bits.1).1,
       labels (book R (T.run bits.1).1 bits.2.1),
       extraMask R K L q (T.run bits.1).1 bits.2.1) := by
  obtain ⟨hf,hk,hl⟩ := (unpack T R K L q bits).mp ha.2.2
  have hh := heads_correct R h (T.run bits.1).1.1 (T.run bits.1).1.2 _ ht hf
  have hs₁ := (sampled T bits.1 hs).2
  have he := decoded T R K L bits ht hf
  have hs₂ : (sorted T R K L bits).2 = K.mask (book R (T.run bits.1).1 bits.2.1).1 := by
    rw [sorted,he]
    exact K.correct _ _ hk
  have hs₃ : (fun S => L.charge (ticket T R K L q S bits)) =
      charged L q (book R (T.run bits.1).1 bits.2.1) := by
    funext S
    rw [ticket,he]
    exact L.correct _ _ (ha.2.1 S) (fits_array.mp hl S)
  rw [receipts,hs₁,he,hh,hs₂,hs₃]
  rfl

end HexagonV2.Ports
