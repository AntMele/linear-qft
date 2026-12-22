import HexagonV2.Transport.Links

/-!
# A board for every binary scale

The checked expander family decreases the number of vertices by a
factor of four. For binary scale k we use its level ⌊k/2⌋ above a
fixed starting level. Restricting the input vertices and padding
empty outputs then gives exactly the desired size.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def resize (a : Ports l r d) (e : Fin m ↪ Fin l) (f : Fin r ↪ Fin n) : Ports m n d :=
  fun i j => f (a (e i) j)

variable {a₀ : Ports l r d} (e : Fin m ↪ Fin l) (f : Fin r ↪ Fin n)

theorem resize_col (a : Ports l r d) (i : Fin m) :
    (graph (resize a e f)).col i = ((graph a).col (e i)).image f := by
  simp only [graph,image_image,Function.comp_def]
  rfl

theorem resize_regular (hr : (graph a₀).Regular d) : (graph (resize a₀ e f)).Regular d := by
  intro i
  rw [resize_col,card_image_of_injective _ f.injective,hr]

theorem resize_spread {R : ℝ} (hr : (graph a₀).Expands d R) :
    (graph (resize a₀ e f)).Expands d R := by
  intro S hs
  have he : (graph (resize a₀ e f)).neighbors S =
      ((graph a₀).neighbors (S.image e)).image f := by
    simp only [Decoder.Graph.neighbors,image_biUnion,biUnion_image]
    exact Finset.biUnion_congr rfl fun i _ => resize_col e f _ i
  have hp := hr (S.image e) (by rwa [card_image_of_injective _ e.injective])
  rw [card_image_of_injective _ e.injective] at hp
  rw [he,card_image_of_injective _ f.injective]
  exact hp

theorem resize_thin (ht : Thin a₀ b) : Thin (resize a₀ e f) b := by
  intro j
  by_cases h : ∃ t, f t = j
  · obtain ⟨t,rfl⟩ := h
    apply le_trans _ (ht t)
    refine card_le_card_of_injOn e ?_ e.injective.injOn
    intro i hi
    change i ∈ (graph (resize a₀ e f)).row (f t) at hi
    rw [row_col,resize_col] at hi
    obtain ⟨j,hj,h⟩ := mem_image.mp hi
    cases f.injective h
    exact (row_col ..).mpr hj
  · have he : (graph (resize a₀ e f)).row j = ∅ := by
      ext i
      rw [row_col,resize_col,mem_image]
      simp only [notMem_empty,iff_false]
      exact fun ⟨t,_,ht⟩ => h ⟨t,ht⟩
    simp [he]

open LinearQFT.Expanders

def slots (s k : ℕ) := 2^s * 2^k

theorem slots_succ (s k : ℕ) : slots s (k+1) = 2 * slots s k := by
  unfold slots
  rw [pow_succ]
  ring

structure Stock (s d b : ℕ) where
  board : ∀ (m k : ℕ), m ≤ 2 * slots s k → Board m (slots s k) k d b

def base (M : Machine) := M.net.reader.start + 2*M.bottom 1
def index (M : Machine) (k : ℕ) := M.bottom 1 + k/2

theorem fits_level (M : Machine) (k : ℕ) :
    M.net.slotsAt (index M k) ≤ slots (base M) k ∧
    2 * slots (base M) k ≤ M.net.slotsAt (index M k + 1) := by
  unfold slots base index Network.slotsAt Encoder.width
  rw [← pow_add,show 2 * 2 ^ (M.net.reader.start + 2 * M.bottom 1 + k) =
    2 ^ (M.net.reader.start + 2 * M.bottom 1 + k + 1) by rw [pow_succ,mul_comm]]
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> omega

theorem fits_radius (M : Machine) (k : ℕ) :
    (((2:ℕ)^k : ℕ):ℝ) ≤ μ * M.net.slotsAt (index M k+1) := by
  have hm : 1 ≤ μ * (↑(2 ^ base M : ℕ) : ℝ) := by
    simpa [base,Machine.size,Network.slotsAt,Encoder.width] using (M.room 1)
  have hh : slots (base M) k ≤ M.net.slotsAt (index M k+1) := by
    have := (fits_level M k).2
    omega
  calc
    _ ≤ μ * (↑(2 ^ base M : ℕ) : ℝ) * (↑(2 ^ k : ℕ) : ℝ) :=
      le_mul_of_one_le_left (by positivity) hm
    _ = μ * (↑(slots (base M) k) : ℝ) := by rw [slots,Nat.cast_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) mu_pos.le

theorem stock : ∃ s d b, Nonempty (Stock s d b) := by
  obtain ⟨M⟩ := machine
  refine ⟨base M,1024,2^M.net.bits,⟨⟨?_⟩⟩⟩
  intro m k h
  let e := Fin.castLEEmb (h.trans (fits_level M k).2)
  let f := Fin.castLEEmb (fits_level M k).1
  have hv := M.net.valid (index M k)
  refine ⟨resize (M.net.ports (index M k)) e f,resize_thin e f (fun j => (hv.bounded j).le),?_⟩
  intro x hx i hi
  refine routed hv.positive (resize_regular e f hv.regular) (resize_spread e f hv.spread)
    ((Nat.cast_le.mpr hx).trans (fits_radius M k)) ?_ hi
  exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

end HexagonV2.Transport
