import HexagonV2.Banks.Match

/-!
# Word and group positions

A table contains four intervals of length 2^D. Each word belongs to
a single group because the interval length is a multiple of the word
width. This remains true up to the last bit of the last word.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem row_lt (hm : m*2^D = 2^p) (i : Fin m) : i.val < 2^p :=
  i.isLt.trans_le ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^D)).trans_eq hm)

theorem index_lt {i j : ℕ} (hi : i < m) (hj : j < b) : b*i+j < b*m := by
  have hh := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at hh
  omega

theorem index_eq {i j k l : ℕ} (hj : j < b) (hl : l < b) :
    b*i+j = b*k+l ↔ i=k ∧ j=l := by
  constructor
  · intro h
    have hh := congrArg (· / b) h
    simp only [add_comm (b*_), Nat.add_mul_div_left _ _ (by omega : 0 < b),
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hl, zero_add] at hh
    subst k
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem divmod_eq {x y : ℕ} (h : x / b = y / b) (k : x % b = y % b) : x = y := by
  calc
    x = x % b + b*(x / b) := (Nat.mod_add_div x b).symm
    _ = y := by rw [h,k,Nat.mod_add_div]

def seg (k : Fin 4) (j : Fin (2^D)) : Fin (2^(D+2)) :=
  ⟨k.val * 2^D + j.val,by
    rw [pow_add, show 2^2 = 4 by decide, mul_comm k.val]
    exact index_lt k.isLt j.isLt⟩

@[simp] theorem seg_eq {k l : Fin 4} {x y : Fin (2^D)} :
    seg k x = seg l y ↔ k=l ∧ x=y := by
  simp only [Fin.ext_iff, seg, mul_comm _ (2^D), index_eq x.isLt y.isLt]

abbrev Pair (q g : ℕ) := Fin g × Fin q

abbrev InPos (q g : ℕ) := Fin (q*(g+1)) ⊕ Pair q g

abbrev TablePos (m D u : ℕ) := Fin m × Fin (2^(D+2)) ⊕ Fin (2^u)

def addr (s : Pair q g) := q*s.1.val+s.2.val

def packet (h : q*(g+1) = m*2^D) (s : Pair q g) : Fin m :=
  ⟨addr s / 2^D,(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [← h]
    exact index_lt (s.1.isLt.trans (Nat.lt_succ_self _)) s.2.isLt)⟩

def offset (D : ℕ) (s : Pair q g) : Fin (2^D) :=
  ⟨addr s % 2^D,Nat.mod_lt _ (by positivity)⟩

theorem packet_eq (h : q*(g+1) = m*2^D) (hd : q ∣ 2^D)
    (s : Pair q g) (i : Fin m) (hi : q*s.1.val / 2^D = i.val) : packet h s = i := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt s.2.isLt
  obtain ⟨r,hr⟩ := hd
  apply Fin.ext
  change (q*s.1.val+s.2.val) / 2^D = i.val
  rw [← hi, hr, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, add_comm,
    Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt s.2.isLt, zero_add,
    Nat.mul_div_right _ hq]

theorem packet_inj {h : q*(g+1) = m*2^D} {s t : Pair q g} :
    packet h s = packet h t ∧ offset D s = offset D t ↔ s=t := by
  constructor
  · rintro ⟨ha,hb⟩
    have he : addr s = addr t := divmod_eq (b:=2^D)
      (congrArg Fin.val ha) (congrArg Fin.val hb)
    obtain ⟨h₁,h₂⟩ := (index_eq s.2.isLt t.2.isLt).mp he
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  · rintro rfl
    exact ⟨rfl,rfl⟩

end HexagonV2.Banks
