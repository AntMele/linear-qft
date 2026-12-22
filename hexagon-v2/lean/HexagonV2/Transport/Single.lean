import HexagonV2.Transport.Render

/-!
# A uniform resource bound for one board

We use L slots as a common upper bound for the destination side of a
board. Constant-size changes of format and copies of the input record
are charged here.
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

variable {X Y Z C M N Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg C] [Reg M] [Reg N] [Reg Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype C] [Fintype M] [Fintype N] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq C] [DecidableEq M] [DecidableEq N]
  [DecidableEq Q] {g₁ g₂ d₁ d₂ f₁ f₂ h₁ h₂ : ℕ}

def allot (c d z : ℕ) := 2000 * (c+d+z+1)

theorem Board.one (G : Board m n k d b) (hc : Layers d b c)
    {payload : X → Fin m → A} {header : X → D} {inspect : D → Marks m × Marks m}
    {decode : (Fin n → A) → Y}
    (hp : Computes payload g₁ d₁) (hh : Computes header g₂ d₂)
    (hi : Computes inspect g s) (ho : Computes decode a t)
    {L z : ℕ} (hm : m ≤ 4*L) (hn : n ≤ L) (hw : width A ≤ w+1)
    (hg : g₁+g₂+g+a ≤ z*L*(w+1)) (hd : d₁+d₂+t ≤ z) (hs : s ≤ fans w z) :
    (G.pulse payload header inspect decode).One L k w (allot c d z) := by
  refine ⟨?_,(G.pulse_cost _ _ _ _ hc hp hh hi ho).mono ?_ ?_ ?_ ?_⟩
  · have hh := Nat.mul_le_mul_right d hm
    simp only [Pins,width_array,width_bool,Fintype.card_fin,mul_one]
    unfold allot
    ring_nf at hh ⊢
    omega
  · apply (Nat.add_le_add hg (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (show m+n ≤ 5*L by omega))
      (show width A+k+1 ≤ w+k+2 by omega))).trans
    unfold span allot
    ring_nf
    omega
  · have hl := (Nat.clog_mono_right 2 hw).trans (log_step w)
    unfold fans allot
    ring_nf
    omega
  · unfold allot
    omega
  · unfold fans at hs
    unfold time allot
    ring_nf at hs ⊢
    omega

variable {P : Script X Y Q} {L z : ℕ}

omit [Fintype Q] in
theorem Script.One.carry (h : P.One L k w c) (E : Type) [Reg E] [Fintype E] [DecidableEq E]
    (he : width E ≤ L*(w+1)) :
    (P.carry E).One L k w (c+9) := by
  refine ⟨h.width_le.trans (Nat.mul_le_mul_right _ (by omega)),
    (h.cost.carry E).mono ?_ ?_ ?_ ?_⟩
  · unfold span
    ring_nf at he ⊢
    omega
  · unfold fans
    ring_nf
    omega
  · omega
  · unfold time
    ring_nf
    omega

omit [Fintype Q] in
theorem Script.One.pre (h : P.One L k w c) {f : Z → X} (hf : Computes f m n)
    (hw : width P.W ≤ z * L * (w+1))
    (hg : m ≤ z * L * (w+1)) (hd : n ≤ z) :
    (P.pre f).One L k w (c+10*z+9) := by
  refine ⟨h.width_le.trans (Nat.mul_le_mul_right _ (by omega)),
    (h.cost.pre hf).mono ?_ ?_ ?_ ?_⟩
  · unfold span
    ring_nf at hw hg ⊢
    omega
  · unfold fans
    ring_nf
    omega
  · omega
  · unfold time
    ring_nf
    omega

omit [Fintype X] [Fintype Y] [Fintype Q] in
theorem Script.One.larger (h : P.One L k w c) (hL : L ≤ l) (hk : k ≤ u) (hc : c ≤ a) :
    P.One l u w a := h.mono hL hk le_rfl hc hc

end HexagonV2.Transport
