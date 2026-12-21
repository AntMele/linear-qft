import UnitaryQFT.Product.BandSize
import UnitaryQFT.Product.Accept
import UnitaryQFT.Product.SecondAxisJoint

/-! The two uses of the mask circuit. Correlating the first transcript
provides the inner factor of the second. Both use the same decoder.
The estimates apply to the entire output vector at each fixed input. -/
noncomputable section
namespace UnitaryQFT.Product.Band
open LinearQFT LinearQFT.Circuit Finset Matrix Seed Cyclic.Modular SecondAxis
open Encoding hiding Bits
variable {k C m g N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => W m (Fin k)
local notation "P" => Planes R m

theorem physical (F : Seed.Family k C R) (hr : Fintype.card R ≤ 4*k)
    (hc : Computes F.candidate (g*k)) (hm : 0 < m) (hn : 0 < N)
    (h : k*m = 2*N) (L : ℝ) (hl : 0 ≤ L) (w u : ℕ) :
    ∃ (r : G → G → P → G → ℂ) (U : Sq ((G × G × G) × P)),
      Compiles U (rate w g C * N) ∧
      (∀ x y z i, U ((x,y,z),i) ((x,y,z),zeros P) = wave x y * r z y i x) ∧
      (∀ z y x, ∑ i, ‖r z y i x - bandModel F F w w L L z y i x‖^2 ≤
        (1/(2:ℝ)^(N/u+2))^2) := by
  let d := N+4
  obtain ⟨_,h₁,e₁⟩ := first F w d m
  obtain ⟨_,_,h₂,r₂,e₂⟩ := Accept.compile F (Projection.fst (A:=G) (B:=G))
    hr hc hm L hl (fun z => outerAngles F w 0 z.2)
    (fun _ _ => 1) (fun z => wave z.1 z.2) (fun _ => wave_norm ..) h₁ e₁
  obtain ⟨_,h₃,e₃⟩ := correlate F (w:=w) (L:=L) (ε:=1/(2:ℝ)^d)
    h₂ (by positivity) r₂ e₂
  obtain ⟨_,h₄,e₄⟩ := second F h₃ e₃
  obtain ⟨U,r,h₅,r₅,e₅⟩ := Accept.compile F (Projection.fst (A:=G) (B:=G × G))
    hr hc hm L hl (fun z => outerAngles F w z.2.2 z.2.1)
    (fun z => secondFactor F F w L z.2.2)
    (fun z => wave z.1 z.2.1) (fun _ => wave_norm ..) h₄ e₄
  exact ⟨fun z y i x => r (x,y,z) i,U,h₅.mono (cost_bound hm F.positive hn h hr w g C),
    fun x y z => r₅ (x,y,z),fun z y x => (e₅ (x,y,z)).trans
      (pow_le_pow_left₀ (by positivity) (error_bound N u) 2)⟩

end UnitaryQFT.Product.Band

namespace UnitaryQFT.Product.Cyclic.Fixed
open LinearQFT LinearQFT.Circuit Filter Seed Represent

theorem transcript (k : ℕ) : TranscriptMask k := by
  intro dy hy
  have ht : 0 < Transfer.dim (threshold k) := by unfold Transfer.dim threshold; positivity
  obtain ⟨v,hv,haxis⟩ := SecondAxis.joint 336 ht hy
  obtain ⟨g,hg⟩ := voting_family
  refine ⟨v,hv,?_⟩
  intro dx hx
  obtain ⟨u,w,N₀,α,hu,hα,hjoint⟩ := haxis hx
  refine ⟨u,Band.rate w g 336 * 800 + 6400,hu,?_⟩
  filter_upwards [Band.room N₀] with s hroom
  intro a j p hlo hhi
  let n := positions (span a j) (Coord k)
  let N := bits p a j (Coord k)
  have he : n*(2*p) = 2*N := by change n*(2*p) = 2*(p*n); ring
  obtain ⟨hN,hN',hsmall,hn,hlog⟩ := hroom n hlo
  obtain ⟨R,fr,dr,F,hr,hdec⟩ := hg n hn hlog
  obtain ⟨r,U,hU,hr₁,he₁⟩ := Band.physical F hr hdec (by unfold p paperWidth; positivity)
    hN' he (α*N) (by positivity) w u
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hjoint F hN hsmall he
  refine ⟨Planes R (2*p),inferInstance,inferInstance,inferInstance,
    SecondAxis.bandModel F F w w (α*N) (α*N),r,U,?_,hU.mono ?_,hr₁,he₁,h₁,h₂,h₃,h₄⟩
  · rw [width_array,width_array,width_bool,mul_one,Fintype.card_fin]
    have hb : 2*p*Fintype.card R ≤ 8*N :=
      (Nat.mul_le_mul_left _ hr).trans_eq (by rw [show 2*p*(4*n) = 4*(n*(2*p)) by ring,he];ring)
    rw [add_mul]
    change N < 800*s at hhi
    omega
  · rw [add_mul,mul_assoc (Band.rate w g 336) 800 s]
    exact (Nat.mul_le_mul_left _ hhi.le).trans (Nat.le_add_right _ _)

end UnitaryQFT.Product.Cyclic.Fixed
