import LinearQFT.Circuit.Injection

/-!
Cost of the complete two-pass procedure. The corrections are bounded
for every possible value of the two measurement records. The classical
cost of computing the estimates is separate.
-/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Decoder.Graph Matrix Resource

@[simp] theorem pair_width (p : ℕ) : width (Pair p) = 2*p := by
  unfold Pair
  rw [width_prod, width_word, two_mul]

@[simp] theorem wires_width (p m : ℕ) : width (Wires p m) = m*(2*p) := by
  unfold Wires
  rw [width_array, pair_width, Fintype.card_fin]

@[simp] theorem checks_width (p h : ℕ) : width (Checks p h) = h*(2*p)+h*(2*p) := by
  unfold Checks
  rw [width_prod, wires_width]

@[simp] theorem joint_width (p m h : ℕ) : width (Joint p m h) = m*(2*p)+h*(2*p) := by
  unfold Joint
  rw [width_prod, wires_width, wires_width]

variable {m h d p P : ℕ}

def passGates (p m h d : ℕ) := d*m*(84*p+2) + 3*(h*(2*p))

theorem inspect_cost (h3 : 3 ≤ P) (hp : p ≤ P) {G : Graph m h} (hr : G.Regular d) :
    Program P (inspect G p) (passGates p m h d) (m*(2*p)+h*(2*p)+1) 0 := by
  have hc := (Program.coherent (network_cost h3 p hr)).pre
    (Program.read (Wires p m) (checkRead hp h))
  have hk (i : Wires p h) : (inspect G p).K i =
      (Program.before (network p G.interactions) (measureRight (Wires p m) (readAll p h))).K i :=
    (Matrix.mul_assoc _ _ _).symm
  exact (hc.rename (Equiv.refl (Wires p h)) hk).mono
    (by rw [wires_width]; exact le_rfl)
    (by rw [joint_width, wires_width, wires_width]; omega) le_rfl

def checkGates (p m h d : ℕ) := 2 * passGates p m h d + 2 * (m * (3*(p+p)))

theorem reads_cost (h3 : 3 ≤ P) (hp : p ≤ P) {G : Graph m h} (hr : G.Regular d) :
    Program P (twoReads G p) (checkGates p m h d) (m*(2*p)+2*(h*(2*p))+1) 0 := by
  have hc := inspect_cost h3 hp hr
  have he := Program.coherent (exchange_cost (P := P) p m)
  have he' := Program.coherent ((exchange_cost (P := P) p m).left (Wires p h))
  have hfst := (hc.left (Wires p h)).post (V := fun _ => onLeft (exchange p m) (Wires p h))
    (fun _ => he')
  have hlast := (hfst.joint hc).post (V := fun _ => exchange p m) (fun _ => he)
  exact hlast.mono (by unfold checkGates; omega)
    (by rw [width_prod,wires_width,wires_width]; omega) le_rfl

def fixGates (p m h d : ℕ) := checkGates p m h d + m*(46*p+1)

theorem correcting_cost (h3 : 3 ≤ P) (hp : p ≤ P) (C : Code h) :
    Program P (correcting C p) (fixGates p (4*h) h C.d) ((4*h)*(2*p)+2*(h*(2*p))+p+1) 0 := by
  have hc := reads_cost h3 hp C.regular
  have he (o : Checks p h) := Program.coherent (repair_cost h3 hp (estimate C o))
  exact (hc.post (V := fun o => repair (estimate C o)) he).mono le_rfl
    (by rw [wires_width]; omega) le_rfl

theorem controller_cost (h3 : 3 ≤ P) (hp : p ≤ P) (C : Code h) :
    Program P (controller C p) (fixGates p (4*h) h C.d) ((4*h)*(2*p)+2*(h*(2*p))+p+1) 0 := by
  have hg := Program.layout (P := P)
    (Wiring.assoc (Wires p (4*h)) (Wires p h) (Wires p h)).symm
  exact (hg.seq (correcting_cost h3 hp C)).mono (by omega)
    (by simp only [width_prod,wires_width]; omega) le_rfl

theorem fix_bound (hp : 0 < p) (h d : ℕ) :
    fixGates p (4*h) h d ≤ (172*d+62)*(4*h)*p := by
  unfold fixGates checkGates passGates
  have ha := Nat.mul_le_mul_left (d*h) hp
  have hb := Nat.mul_le_mul_left h hp
  nlinarith

end LinearQFT.Circuit
