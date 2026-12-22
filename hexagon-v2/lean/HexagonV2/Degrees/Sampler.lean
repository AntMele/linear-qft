import HexagonV2.Degrees.Test

/-!
# Cost of generating all multiplicities

The charging bound is independent of the constants in the compiled
decoder. At most four bits per bit of precision and per ordinary
factor are charged.
-/

noncomputable section
namespace HexagonV2.Degrees
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Transport
open HexagonV2.Arithmetic HexagonV2.Expansion HexagonV2.Marks HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Multiplicity
open UnitaryQFT.Preprocessing.Wired.Select
open scoped Classical
variable {p g n s k w c a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem bits_width (T : Tree w c) (p : ℕ) :
    width (Bits T p) ≤ 2*(2^w*(p+1)) := by
  have hw := T.width_le
  simp only [Bits,Rolls,Pairing,width_prod,width_word,width_array,Fintype.card_fin]
  ring_nf; omega

theorem read_cost (c : ℕ) : ∃ t : ℕ, ∀ {w p : ℕ}, w ≤ p → ∀ T : Tree w c,
    Computes (read (p:=p) T) (t*(2^w*(p+1))) (t*(p+1)) := by
  obtain ⟨a,ha⟩ := test_cost
  obtain ⟨b,hb⟩ := mux_cost
  obtain ⟨k,hk⟩ := Local.of_fun (fun z : Bool × Bool => z.1 && z.2)
  refine ⟨2*a+2*b+2*c+k+500,fun {w p} hw T => ?_⟩
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have h₀ := (Computes.const (Bits T p) true).fork (Computes.copy (Bits T p))
  have h₁ := h₀.seq (draw_cost (u:=2*p) hb T (Pairing p)
    (by simp [Pairing]; omega) (by omega))
  let Y := ListData (2^w) p
  let Z := Bits T p
  have hx := (back_cost (2^w) p).onFirst (Bool × Z)
  have hy := ((Pick.fst Bool Z).compute.onSecond Y).fork ((ha hg).onFirst (Bool × Z))
  have hz := (Pick.snd Bool Z).compute.onSecond Y
  have hr := h₁.seq (hx.fork ((hy.seq hk).fork hz))
  apply hr.mono
  · have hh := bits_width T p
    have hu := Nat.one_le_pow w 2 (by decide)
    have ht := Nat.mul_le_mul_right (a*(p+1)+k+50) hu
    simp only [width_bool,Z]
    ring_nf at hh ht ⊢
    omega
  · ring_nf; omega

structure Sampler (g p c : ℕ) where
  Coins : Type
  [reg : Reg Coins]
  [finite : Fintype Coins]
  [decEq : DecidableEq Coins]
  mask : Inputs g p → Coins
  expected : Inputs g p → Coins
  run : Coins → Inputs g p × Bool × Coins
  width_le : width Coins ≤ 2*(g*(p+1))
  price_le : ∀ x, price (mask x) ≤ 4*p*degree x.1
  computes : Computes run (c*(g*(p+1))) (c*(p+1))
  valid : ∀ x z, ((run z).2.1=true ∧ (run z).1=x) ↔
      active x.1 x.2 ∧ Fits (mask x) (expected x) z
  correct : ∀ x z, Expansion.active x.1 x.2 → Fits (mask x) (expected x) z →
      run z=(x,true,mask x)
attribute [instance] Sampler.reg Sampler.finite Sampler.decEq

theorem sampler : ∃ c : ℕ, ∀ {w p : ℕ}, w ≤ p → Nonempty (Sampler (2^w) p c) := by
  obtain ⟨k,hk⟩ := Marks.tree
  obtain ⟨c,hc⟩ := read_cost k
  refine ⟨c,fun {w p} hw => ?_⟩
  obtain ⟨T⟩ := hk w
  exact ⟨⟨Bits T p,fun x => drawMask T (chart x),fun x => drawExpected T (chart x),
    read T,bits_width T p,fun x => bound T x hw,hc hw T,accepted T,right T⟩⟩

end HexagonV2.Degrees
