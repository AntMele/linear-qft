import HexagonV2.Lookup.Ready

/-!
# Absorbing the constant number of extra slots

Padding the high address bits and the table with zeros preserves the
answer to every query. A constant number of added address bits is
enough to absorb the compressor's fixed expansion factor.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- A fixed increase in the address width accommodates the constant
factor of extra output slots of the compressor. -/
def slack (s : ℕ) := 8*s+32

theorem slack_bound (s : ℕ) : 2^s*(slack s+1)^4 ≤ 2^(slack s) := by
  have hh : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have ht : slack s+1 ≤ 2^(s+6) := by
    rw [pow_add]
    norm_num
    unfold slack
    omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 4)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold slack; omega)

theorem padded_length (s : ℕ) (h : 2^k*(u+1)^4 ≤ 2^u) :
    2^s*2^k*(u+slack s+1)^4 ≤ 2^(u+slack s) := by
  have hh : u+slack s+1 ≤ (u+1)*(slack s+1) := by ring_nf; omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 4)).trans
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul h (slack_bound s))
  exact le_of_eq (by ring)

def extendQueries (w : ℕ) (x : Queries n u) : Queries n w :=
  fun i => ((x i).1,widen w (x i).2.1,(x i).2.2)

@[simp] theorem extend_population (x : Queries n u) (w : ℕ) :
    population (extendQueries w x) = population x := rfl

theorem extend_answers (hw : u ≤ w) (x : Queries n u) (y : Word (2^u)) :
    Answers (extendQueries w x) (widen (2^w) y) ↔ Answers x y := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  simp only [Answers,extendQueries,bit,widened _ hh,widened _ hw]

theorem extend_cost (h : n*(w+1)^4 ≤ 2^w) (u : ℕ) :
    Cost (2^w) (w+1) 30 (extendQueries (n:=n) (u:=u) w) := by
  have hh := (Computes.copy Bool).tensor ((pick_widen w u).compute.tensor (Computes.copy Bool))
  have he := (Nat.mul_le_mul_left n (Nat.le_self_pow (by decide : 4 ≠ 0) (w+1))).trans h
  apply Cost.of_comp (hh.rows (Fin n))
  · simp only [width_word,width_bool,Fintype.card_fin]
    ring_nf at he ⊢
    omega
  · omega

def paddedRate (l c : ℕ) := (50+12*c)*(2^l)^3

theorem increase (u l : ℕ) : u+l+1 ≤ 2^l*(u+1) := by
  have ht : l+1 ≤ 2^l := Nat.lt_two_pow_self
  exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right (u+1) ht)

theorem shorten (R : Reader n (u+l) c) (h : n*(u+l+1)^4 ≤ 2^(u+l)) :
    Nonempty (Reader n u (paddedRate l c)) := by
  let f := extendQueries (n:=n) (u:=u) (u+l)
  let g := widen (s:=2^u) (2^(u+l))
  have hs := Scale.table (u+l)
  have he := (extend_cost h u).tensor (Cost.copy hs R.width_le)
  have hg : Cost (2^(u+l)) (u+l+1) 10 g := by
    exact Cost.of_comp (pick_widen _ _).compute (by rw [width_word]) (by omega)
  have hm : 2^(u+l) ≤ 2^l * 2^u := by rw [pow_add,mul_comm]
  have hw := increase u l
  have hc := (he.seq (Cost.as_cost R.costs)).factor hm hw
  have hv := ((he.tensor hg).seq (Cost.as_cost R.computes)).factor hm hw
  have ha := Nat.le_self_pow (by decide : 3 ≠ 0) (2^l)
  have hc' := hc.mono (Nat.mul_le_mul (by omega) ha :
    _ ≤ (50+12*c)*(2^l)^3)
  have hv' := hv.mono (Nat.mul_le_mul (by omega) ha :
    _ ≤ (50+12*c)*(2^l)^3)
  refine ⟨⟨R.Coins,fun x => R.mask (f x),fun x => R.expected (f x),
    fun z => R.charge (f z.1,z.2),fun z => R.verify ((f z.1.1,z.1.2),g z.2),
    hc'.width_le,?_,hv'.comp,hc'.comp,?_,fun _ _ => R.correct _ _⟩⟩
  · intro x
    have hh := Nat.pow_le_pow_left hw 3
    rw [mul_pow] at hh
    apply (R.price_le (f x)).trans
    change c*population x*(u+l+1)^3 ≤ _
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [paddedRate]
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : c ≤ 50+12*c))))
    exact le_of_eq (by ring)
  · intro x z y
    rw [R.valid]
    exact and_congr_right (fun _ => extend_answers (Nat.le_add_right u l) x y)

theorem padded_reading (s : ℕ) (h : Reading c) :
    ∀ k u, 2^k*(u+1)^4 ≤ 2^u → Nonempty (Reader (2^s*2^k) u (paddedRate (slack s) c)) := by
  intro k u hu
  have hh := padded_length s hu
  obtain ⟨R⟩ := h _ _ hh
  exact shorten R hh

end HexagonV2.Lookup
