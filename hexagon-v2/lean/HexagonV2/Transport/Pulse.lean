import HexagonV2.Transport.Boards
import HexagonV2.Transport.Verify

/-!
# A single verified movement

Each source reports two bits in the final check. The first tells us
whether to charge its ports. The second tells us whether to route the
record. A charged record that should stay behind has every port off.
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

structure Layers (d b c : ℕ) : Prop where
  route : PathsCost d b c
  move : Neighbors (Bool × (Fin d → Bool)) Bool (d+b) c

theorem layers (d b : ℕ) : ∃ c, Layers d b c := by
  obtain ⟨u,hu⟩ := paths_cost d b
  obtain ⟨v,hv⟩ := neighbors (Bool × (Fin d → Bool)) Bool (d+b)
  refine ⟨u+v,⟨?_,?_⟩⟩
  · intro m n a ha k
    exact (hu a ha k).mono (by ring_nf; omega) (by ring_nf; omega)
  · intro I J _ _ _ _ S f h₁ h₂ he
    exact (hv I J S f h₁ h₂ he).mono (by ring_nf; omega) (by omega)

theorem charge_cost (d m : ℕ) :
    Computes (charge (m:=m) d) (m*(46*(d+1))) (46*(d+1)) := by
  have hh := (Switch.fanout d).rows (Fin m)
  rw [Fintype.card_fin] at hh
  exact hh.mono le_rfl (by have := (Arithmetic.round_length d).2; omega)

variable {X Y Z C M N Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg C] [Reg M] [Reg N] [Reg Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype C] [Fintype M] [Fintype N] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq C] [DecidableEq M] [DecidableEq N]
  [DecidableEq Q] {g₁ g₂ d₁ d₂ f₁ f₂ h₁ h₂ : ℕ}

namespace Board

variable (G : Board m n k d b)
  (payload : X → Fin m → A) (header : X → D)
  (inspect : D → Marks m × Marks m) (decode : (Fin n → A) → Y)

def pulse : Script X Y (Pins m d) where
  W := Wide m d A
  H := D
  grow z _ := z
  stage z := (decode (transmit G.port (payload z.1,z.2)),header z.1)
  check v := (charge d (inspect v).1,wires G.port (k+1) (inspect v).2)

omit [Fintype X] [DecidableEq X] [Reg X] [Fintype Y] [DecidableEq Y] [Reg Y]
    [Fintype A] [DecidableEq A] in
theorem pulse_answers (x : X) (v w : Marks m) (h : inspect (header x) = (v,w))
    (hy : ∀ i, v i = false → payload x i = zeros A) :
    (G.pulse payload header inspect decode).Answers x
      (decode (rows (G.link w) (payload x)).2) (charge d v) (wires G.port (k+1) w) := by
  intro z
  simp only [Script.raw,pulse,h]
  exact ⟨True.intro,fun hz => by rw [G.transfer w v (payload x) z hy hz]⟩

theorem pulse_cost (hc : Layers d b c)
    (hp : Computes payload g₁ d₁) (hh : Computes header g₂ d₂)
    (hi : Computes inspect g s) (ho : Computes decode a t) :
    (G.pulse payload header inspect decode).Cost
      (g₁+g₂+g+a + (2*c+110*(d+1))*(m+n)*(width A+k+1))
      (27*(Nat.clog 2 (width A)+1)) (d₁+d₂+t+c+9) (s+(c+46*(d+1))*(k+2)) := by
  have hw := wide_cost m d A
  have hs := ((((hp.tensor (Computes.copy (Wide m d A))).seq
    (transmit_cost hc.move G.port G.thin)).seq ho).fork
    (hh.onFirst (Wide m d A)))
  have ht := hi.seq ((charge_cost d m).tensor (hc.route G.port G.thin (k+1)))
  have he : width (Wide m d A) = width A * (m*d) := by
    simp only [Wide,Pins,width_array,Fintype.card_fin,width_bool,mul_one]
    rfl
  rw [he] at hs
  refine ⟨_,_,_,?_,hw,hs.mono le_rfl (by omega),ht.mono le_rfl ?_⟩
  · ring_nf
    omega
  · ring_nf
    omega

end Board

end HexagonV2.Transport
