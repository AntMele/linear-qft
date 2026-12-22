import HexagonV2.Parameters.Capacity

/-!
# Choosing all correction-layer parameters

For L equal to the ceiling binary logarithm of p, use 10L+16 bits
for the local address and 9L+16 bits for the slot within a record.
The group count and the record capacity differ by a factor of 64.
All width bounds hold with the same fixed factor 2^(s+12).
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired

variable {p q t g m D h u v w n H k a b c s r e L : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem available (s c r e : ℕ) : ∃ B p₀, Available s c r e B p₀ := by
  obtain ⟨p₁,hp₁⟩ := eventual_local e
  refine ⟨2^(s+12),p₁+s+c+r+e+16,?_⟩
  intro p hp
  let L := Nat.clog 2 p
  let D := 10*L+16
  let w := p-D
  let h := 9*L+16
  let k := w+6
  let u := p+s+10
  have large : 16 ≤ p := by omega
  have hh : (D+2+1)^4 ≤ p ∧ 3*e*(D+2+1)^3 ≤ p := hp₁ p (by omega)
  have he := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans hh.1
  have hL : p ≤ 2^L ∧ 2^L ≤ 2*p := Frame.round_up p (by omega)
  have hp' : p+1 ≤ 2^(L+1) := by rw [pow_succ]; omega
  have hu : u+1 ≤ 2^(L+2) := by rw [pow_succ]; omega
  obtain ⟨_,hg,hg',_,hq⟩ := Frame.parameters large
  have ht := (Correction.eighth_bounds (l:=p) (by omega)).1
  refine ⟨{
    D := D
    w := w
    h := h
    k := k
    u := u
    large := large
    span := by omega
    scale := Correction.word_divides large
    groups := by rw [←pow_add,show w+D=p by omega]
    qpos := hg
    count := hg'
    qle := hq.le
    qdyad := ⟨_,eighth_power p⟩
    divides := by rw [eighth_power]; exact Nat.pow_dvd_pow _ (by omega)
    coarse := by omega
    localSize := hp'.trans (Nat.pow_le_pow_right (by decide) (by omega))
    globalSize := by omega
    address := by omega
    ww := by omega
    kk := by omega
    rr := by omega
    hh := by omega
    room := enough_records hL.2 (by omega)
    remote := ?_
    slots := batch_room hu (by omega)
    small := local_room hh.1 hL.1 (by omega)
    big := global_room hu (by omega)
    costCopy := by omega
    costSort := enough_sort_bits (by omega) hp' (by omega)
    costHere := hh.2
    costThere := enough_global_bits (by omega) hL.1 hu (by omega)
    localBound := ?_
    sortBound := sort_volume hp' (by omega)
    globalBound := ?_ }⟩
  · rw [show (64:ℕ)=2^6 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end HexagonV2.Ports
