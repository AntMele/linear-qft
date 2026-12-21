import UnitaryQFT.Encoding.Sparse

/-! The independent comparison word has fixed length m. We inspect
only the leading h-w bits. Every suffix contributes to the count. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {a n k m : ℕ}

def splitBits (m d : ℕ) : Fin (2^m) ≃ Fin (2^(min d m)) × Fin (2^(m-d)) :=
  (finCongr (show 2^m = 2^(min d m)*2^(m-d) by rw [← pow_add]; congr 1; omega)).trans
    finProdFinEquiv.symm

def compareBits (d : ℕ) (u : Fin (2^m)) : Bool :=
  decide (((splitBits m d) u).1.val < 3)

theorem comparison {h w : ℕ} (hw : w+2 ≤ h) (hm : h ≤ m) :
    (∑ u : Fin (2^m), if compareBits (h-w) u then (1:ℕ) else 0) = 3*2^(m-(h-w)) := by
  let d := h-w
  let f := fun z : Fin (2^(min d m)) × Fin (2^(m-d)) =>
    if z.1.val < 3 then (1:ℕ) else 0
  have hc : (univ.filter fun i : Fin (2^(min d m)) => i.val < 3).card = 3 := by
    rw [min_eq_left (by unfold d; omega)]
    exact comparison_count hw
  simp only [compareBits,decide_eq_true_eq]
  rw [Equiv.sum_comp (splitBits m d) f,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [f,sum_boole,Nat.cast_id,hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_comm _ _

def draw (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (u : Seed a n k m) : Option (Option (Key a n k)) :=
  let x := (u.2.1, readGroups u.2.2.1)
  if u.1 = 0 then
    if clean u.2.2.1 ∧ x ∈ valid ∧ compareBits (h x - weight x) u.2.2.2 then
      some (some x) else none
  else some none

theorem draw_main (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (u : Seed a n k m) : draw valid h u = some none ↔ u.1 ≠ 0 := by
  unfold draw
  split_ifs <;> simp_all

theorem draw_key (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (u : Seed a n k m) (x : Key a n k) :
    draw valid h u = some (some x) ↔
      u.1 = 0 ∧ u.2.1 = x.1 ∧ (clean u.2.2.1 ∧ readGroups u.2.2.1 = x.2) ∧
        x ∈ valid ∧ compareBits (h x - weight x) u.2.2.2 = true := by
  rcases u with ⟨b,i,g,z⟩
  rcases x with ⟨j,y⟩
  by_cases hb : b = 0
  · by_cases hi : i = j
    · by_cases hg : readGroups g = y
      · simp [draw,hb,hi,hg]
      · simp [draw,hb,hg,apply_ite (fun x => x = some (some (j,y)))]
    · simp [draw,hb,hi,apply_ite (fun x => x = some (some (j,y)))]
  · simp [draw,hb]

theorem draw_valid (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    (u : Seed a n k m) {x : Key a n k} (he : draw valid h u = some (some x)) :
    x ∈ valid := ((draw_key _ _ _ _).mp he).2.2.2.1

theorem key_count (valid : Finset (Key a n k)) (h : Key a n k → ℕ)
    {x : Key a n k} (hx : x ∈ valid) (hw : weight x + 2 ≤ h x) (hm : h x ≤ m) :
    (∑ u : Seed a n k m, if draw valid h u = some (some x) then (1:ℕ) else 0) =
      2^(k*(n-active x.2)) * (3*2^(m-(h x-weight x))) := by
  let f := fun g : Flags n k => if clean g ∧ readGroups g = x.2 then (1:ℕ) else 0
  let c := fun z : Fin (2^m) => if compareBits (h x-weight x) z then (1:ℕ) else 0
  have he (u : Seed a n k m) :
      (if draw valid h u = some (some x) then (1:ℕ) else 0) =
        if u.1 = 0 then if u.2.1 = x.1 then f u.2.2.1 * c u.2.2.2 else 0 else 0 := by
    simp only [draw_key,hx,true_and,f,c]
    split_ifs <;> simp_all
  simp_rw [he]
  simp only [Fintype.sum_prod_type,← ite_sum_zero, sum_ite_eq',mem_univ,if_true,
    ← mul_sum, ← sum_mul]
  rw [show ∑ g, f g = _ from groups_count x.2, show ∑ z, c z = _ from comparison hw hm]

theorem main_count (valid : Finset (Key a n k)) (h : Key a n k → ℕ) (m : ℕ) :
    (∑ u : Seed a n k m, if draw valid h u = some none then (1:ℕ) else 0) =
      3 * 2^(a+(1+k)*n+m) := by
  have hu : (∑ b : Fin 4, if b ≠ 0 then (1:ℕ) else 0) = 3 := by decide
  simp_rw [draw_main]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [sum_const,card_univ,smul_eq_mul,hu,Flags,Bits,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_add,pow_mul,pow_one]
  ring

end UnitaryQFT.Encoding.Sparse
