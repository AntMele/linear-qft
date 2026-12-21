import UnitaryQFT.Classical.Gate

/-! Classical bit accounting for the path recursion. The charge is
for explicit bit strings. In a node with d gates left, signed integer
registers have 4d+4 bits. We charge a linear scan for copying the basis
state, reading the wire positions and updating the input, allowing quadratic cost if
the bits themselves must be addressed. Each signed addition, negation,
shift or copy costs 32 times the register length, and a schoolbook
product costs at most 68 times its square.

Multiplying two four-coordinate numerators requires 16 integer products,
at most 12 additions and at most 12 sign changes. A Hadamard also
adds its two child numerators with a possible sign change. The charges
below include writing the new numerator. -/
namespace UnitaryQFT.Preprocessing.Seed
variable {n : ℕ}

def cell (d : ℕ) := 4*d + 4

def charge (n d adds products : ℕ) :=
  128*(n+d+1)^2 + adds*(32*cell d) + products*(68*cell d^2)

def fee (g : Gate n) (d : ℕ) : ℕ :=
  match g with
  | .H _ => charge n d 36 16
  | .T _ => charge n d 28 16
  | .CNOT _ _ _ => charge n d 8 0

def branches : Gate n → ℕ
  | .H _ => 2
  | .T _ | .CNOT _ _ _ => 1

/-- Only the Hadamard branch makes two recursive calls. -/
def work : List (Gate n) → ℕ
  | [] => charge n 0 4 0
  | g::gs => fee g (gs.length+1) + branches g * work gs

theorem charge_bound {d a p : ℕ} (ha : a ≤ 36) (hp : p ≤ 16) :
    charge n d a p ≤ 65536*(n+d+1)^2 := by
  unfold charge cell
  have h : 4*d+4 ≤ 4*(n+d+1) := by omega
  calc
    _ ≤ 128*(n+d+1)^2 + 36*(32*(4*(n+d+1))) + 16*(68*(4*(n+d+1))^2) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le ((n+d)^2)]

theorem fee_bound (g : Gate n) (d : ℕ) :
    fee g d ≤ 65536*(n+d+1)^2 := by
  cases g <;> exact charge_bound (by decide) (by decide)

theorem work_nodes (gs : List (Gate n)) :
    work gs ≤ (2^(gs.length+1)-1)*(65536*(n+gs.length+1)^2) := by
  induction gs with
  | nil => simpa [work] using charge_bound (n:=n) (d:=0) (a:=4) (p:=0) (by decide) (by decide)
  | cons g gs ih =>
    have hb : branches g ≤ 2 := by cases g <;> simp [branches]
    simp only [work,List.length_cons]
    have hu := ih.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left (by omega :
        n+gs.length+1 ≤ n+(gs.length+1)+1) 2)))
    have hh := Nat.mul_le_mul hb hu
    refine (Nat.add_le_add (fee_bound g _) hh).trans_eq ?_
    have he : 2^(gs.length+1+1)-1 = 1+2*(2^(gs.length+1)-1) := by
      have ha : 0 < 2^(gs.length+1) := by positivity
      rw [pow_succ 2 (gs.length+1)]
      omega
    rw [he,add_mul,one_mul,mul_assoc]

theorem work_bound (gs : List (Gate n)) :
    work gs ≤ 2^(2*n+3*gs.length+19) := by
  refine (work_nodes gs).trans ?_
  calc
    _ ≤ 2^(gs.length+1) * (2^16 * (2^(n+gs.length+1))^2) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
    _ = _ := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; omega

theorem work_exp {s C : ℕ} (gs : List (Gate n)) (hs : 1 ≤ s)
    (hn : n ≤ C*s) (hg : gs.length ≤ C*s) : work gs ≤ 2^((10*C+30)*s) := by
  refine (work_bound gs).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [add_mul,mul_assoc]
  omega

/-- Enumerating every input and output already fits the same exponential
budget. In particular this covers a table of just the diagonal entries. -/
theorem table_exp {s C : ℕ} (gs : List (Gate n)) (hs : 1 ≤ s)
    (hn : n ≤ C*s) (hg : gs.length ≤ C*s) :
    2^n * 2^n * work gs ≤ 2^((10*C+30)*s) := by
  refine (Nat.mul_le_mul_left _ (work_bound gs)).trans ?_
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul,mul_assoc]
  omega

end UnitaryQFT.Preprocessing.Seed
