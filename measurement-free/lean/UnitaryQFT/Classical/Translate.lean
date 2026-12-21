import UnitaryQFT.Classical.Binary

/-! Binary address arithmetic for the overlapping block circuit. Indices
and interval endpoints are little-endian bit strings of a common width.
The step count charges one transition of a fixed Boolean circuit per
bit and one for the end of the string. Arithmetic on natural numbers
occurs only in the specification and the transition counter. -/
namespace UnitaryQFT.Preprocessing.Translate

abbrev Bits := List Bool

structure Result where
  bits : Bits
  carry : Bool
  steps : ℕ
  deriving Repr

def sumBit (a b c : Bool) : Bool := a ^^ b ^^ c
def carryBit (a b c : Bool) : Bool := (a && b) || ((a ^^ b) && c)

theorem adder :
    ∀ a b c : Bool, (sumBit a b c).toNat + 2*(carryBit a b c).toNat =
      a.toNat+b.toNat+c.toNat := by decide

/-- Setting both flags to true computes x − y. The last carry is then
the comparison x ≥ y. -/
def ripple (flip : Bool) : Bool → Bits → Bits → Result
  | c, [], _ => ⟨[],c,1⟩
  | c, a::xs, ys =>
    let b := ys.headI ^^ flip
    let r := ripple flip (carryBit a b c) xs ys.tail
    ⟨sumBit a b c :: r.bits,r.carry,r.steps+1⟩

theorem steps (flip c : Bool) (x y : Bits) :
    (ripple flip c x y).steps = x.length + 1 := by
  induction x generalizing y c with
  | nil => rfl
  | cons a xs ih => simp only [ripple,ih,List.length_cons]

def word (d x : ℕ) := Binary.put d x []

@[simp] theorem word_length (d x : ℕ) : (word d x).length = d := by
  simp [word]

private theorem lowBit (x : ℕ) : (x%2 == 1).toNat = x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl

private theorem invBit (x : ℕ) : ((x%2 == 1) ^^ true).toNat + x%2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl

private theorem ripple_spec (f c : Bool) (d x y : ℕ) (hx : x < 2^d) (hy : y < 2^d) :
    let r := ripple f c (word d x) (word d y)
    ∃ z < 2^d, r.bits = word d z ∧
      (if f then x + 2^d + c.toNat = z + y + 1 + 2^d*r.carry.toNat
       else x + y + c.toNat = z + 2^d*r.carry.toNat) := by
  induction d generalizing c x y with
  | zero =>
    have h₁ : x = 0 := by simpa using hx
    have h₂ : y = 0 := by simpa using hy
    refine ⟨0,by decide,rfl,?_⟩
    cases f <;> simp [word,Binary.put,ripple,h₁,h₂]
  | succ d ih =>
    rw [pow_succ] at hx hy
    let a := (x%2 == 1)
    let b := (y%2 == 1) ^^ f
    let s := sumBit a b c
    let t := carryBit a b c
    let r := ripple f t (word d (x/2)) (word d (y/2))
    have hr : ripple f c (word (d+1) x) (word (d+1) y) =
        ⟨s :: r.bits,r.carry,r.steps+1⟩ := rfl
    obtain ⟨z,hz,hbits,he⟩ := ih t (x/2) (y/2) (by omega) (by omega)
    have hs : s.toNat ≤ 1 := by cases s <;> decide
    rw [hr]
    refine ⟨2*z+s.toNat,by rw [pow_succ]; omega,?_,?_⟩
    · change s :: r.bits = _
      rw [show r.bits = word d z from hbits]
      have h : ((2*z+s.toNat)%2 == 1) = s := by
        cases s <;> simp
      simp only [word,Binary.put,h,show (2*z+s.toNat)/2 = z by omega]
    · have ha : a.toNat = x%2 := lowBit _
      have ht : s.toNat+2*t.toNat = a.toNat+b.toNat+c.toNat := adder _ _ _
      dsimp only
      rw [pow_succ, mul_right_comm (2^d) 2 r.carry.toNat]
      change (if f then _ = _ + 2^d*r.carry.toNat else _ = _ + 2^d*r.carry.toNat) at he
      cases f with
      | false =>
        have hb : b.toNat = y%2 := by simp [b,lowBit]
        simp only [Bool.false_eq_true, if_false] at he ⊢
        omega
      | true =>
        have hb : b.toNat + y%2 = 1 := invBit _
        simp only [if_true] at he ⊢
        omega

variable {d x y : ℕ}

theorem plus (h : x+y < 2^d) :
    (ripple false false (word d x) (word d y)).bits = word d (x+y) := by
  obtain ⟨z,hz,hb,he⟩ := ripple_spec false false d x y (by omega) (by omega)
  simp only [Bool.false_eq_true,if_false,Bool.toNat_false] at he
  cases h₀ : (ripple false false (word d x) (word d y)).carry <;>
    simp [h₀] at he <;> exact hb.trans (congrArg _ (by omega))

theorem minus (hx : x < 2^d) (hy : y < 2^d) :
    let r := ripple true true (word d x) (word d y)
    (r.carry = true ↔ y ≤ x) ∧ (y ≤ x → r.bits = word d (x-y)) := by
  obtain ⟨z,hz,hb,he⟩ := ripple_spec true true d x y hx hy
  simp only [if_true,Bool.toNat_true] at he
  dsimp only
  cases h₀ : (ripple true true (word d x) (word d y)).carry <;> simp [h₀] at he
  · have hh : x < y := by omega
    simp [not_le.mpr hh]
  · have hh : y ≤ x := by omega
    simp [hh,hb,show z = x-y by omega]

/-- On the half-open interval [start, stop), replace i by i − start + dest. -/
structure Segment (α : Type) where
  start : α
  stop : α
  dest : α
  deriving Repr

abbrev Layout := List (Segment ℕ)

def store (d : ℕ) (u : Segment ℕ) : Segment Bits :=
  ⟨word d u.start, word d u.stop, word d u.dest⟩

def Fits (d : ℕ) (L : Layout) : Prop :=
  ∀ u ∈ L, u.start < 2^d ∧ u.stop < 2^d ∧ u.dest < 2^d

def index (x : ℕ) : Layout → ℕ
  | [] => x
  | u::L => if u.start ≤ x ∧ x < u.stop then x-u.start+u.dest else index x L

/-- Each interval uses two subtractions for the two comparisons.
The first difference is the local offset if this interval is selected. -/
def translate (x : Bits) : List (Segment Bits) → Bits × ℕ
  | [] => (x,1)
  | u::L =>
    let a := ripple true true x u.start
    let b := ripple true true x u.stop
    let next :=
      if a.carry && !b.carry then
        let r := ripple false false a.bits u.dest
        (r.bits,r.steps)
      else translate x L
    (next.1,a.steps+b.steps+1+next.2)

theorem translate_eq {L : Layout} (h : Fits d L) (hx : x < 2^d) (he : index x L < 2^d) :
    (translate (word d x) (L.map (store d))).1 = word d (index x L) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    obtain ⟨hs,ht,_⟩ := h u (by simp)
    have ha := minus hx hs
    have hb := minus hx ht
    have hc : ((ripple true true (word d x) (word d u.start)).carry &&
        !(ripple true true (word d x) (word d u.stop)).carry) = true ↔
        u.start ≤ x ∧ x < u.stop := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        ha.1, ne_eq, hb.1,not_le]
    simp only [List.map_cons,store,translate,index,hc] at he ⊢
    split_ifs at he ⊢ with hmem
    · rw [ha.2 hmem.1]
      exact plus he
    · exact ih (fun v hv => h v (by simp [hv])) he

@[simp] theorem length_ripple (f c : Bool) (x y : Bits) :
    (ripple f c x y).bits.length = x.length := by
  induction x generalizing y c with
  | nil => rfl
  | cons a xs ih => simp only [ripple,ih,List.length_cons]

theorem translate_steps (x : Bits) (L : List (Segment Bits)) :
    (translate x L).2 ≤ (L.length+1)*(3*(x.length+1)+1) := by
  induction L with
  | nil => simp [translate]
  | cons u L ih =>
    simp only [translate,steps,List.length_cons]
    split <;> try simp only [length_ripple]
    all_goals rw [Nat.succ_mul (L.length+1)]
    · have h : 3*(x.length+1)+1 ≤ (L.length+1)*(3*(x.length+1)+1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · omega

end UnitaryQFT.Preprocessing.Translate
