import UnitaryQFT.Events.Replies

/-! Use one fixed number of slots regardless of the sampled degrees. Over the admitted requests the physical and logical averages agree exactly. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def codec (s t : ℕ) := (gridCodec s t).prod bitCodec

def slots (c : Machine) (J p : ℕ) := c.size (2^Replicate.height J p)

variable (c : Machine) (J p : ℕ)

def allocate (x : Boxes m s t) (y : Form m (s+t)) :=
  Replicate.produce c (codec s t) p (Replicate.height J p) (send p x y)

def gather (x : Boxes m s t) (y : Form m (s+t)) (z : Rolls (slots c J p) p s t) :=
  Gather.collect (Drawing.reduce (s+t)) c (codec s t) (rep (s+t)) p
    (Replicate.height J p) (send p x y) (feedback z)

noncomputable section

def attempt (h b d : ℕ) (x : Boxes m s t) (y : Form m (s+t))
    (z : Rolls (slots c J p) p s t) (r : Pad p) :=
  let v := allocate c J p x y
  if passes b y v z r then
    factors (p:=p) h b d x y (gather c J p x y z) * product h b v z
  else 0

def selected (h b d : ℕ) (x : Boxes m s t) (y : Form m (s+t)) :=
  if eligible p d y then
    avg (fun z : Rolls (slots c J p) p s t => avg (attempt c J p h b d x y z)) else 0

def branch (h b d : ℕ) (x : Boxes m s t) :=
  avg (fun z : Coins m (s+t) p =>
    if valid z then selected c J p h b d x (label z) else 0)

theorem agree (hk : s+t < p) (hd : d ≤ J) (x : Boxes m s t) (y : Form m (s+t)) :
    selected c J p h b d x y = conditional p h b d x y := by
  rw [selected,conditional]
  split
  · rename_i he
    have hc : Replicate.total (send p x y) ≤ J*Select.slots p := by
      rw [send_total hk]
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp he).2).trans (Nat.mul_le_mul_right _ hd)
    have hv : Replicate.Copies (send p x y) (allocate c J p x y) :=
      Replicate.generated (codec s t) c (send p x y) hc
    obtain ⟨a,ha,hr⟩ := Gather.generated (Drawing.reduce (s+t)) c (codec s t) (rep (s+t))
      (send p x y) hc
    rw [←independent hk ha hv (fun u : MatrixOf y (Full p s t) => avg (evaluate h b d x u))]
    apply congrArg avg
    funext z
    apply congrArg avg
    funext r
    have ht := returned (h:=h) (b:=b) (d:=d) hk ha hv z (gather c J p x y z) (hr (feedback z))
    unfold attempt
    dsimp only [allocate]
    rw [passes_eq hk ha hv,ht]
    rfl
  · rfl

theorem allocation (q : Ready p (s+t) h b d)
    (hk : s+t < p) (hd : d ≤ J) (hb : 2 ≤ b) (hm : m ≤ 2^p) (x : Boxes m s t) :
    quickBatch p h b d x + branch c J p h b d x = clipped p (s+t) h b d (volumes x) := by
  unfold branch
  simp only [agree c J p hk hd]
  exact corrected q hb hm x

end

end Events

end UnitaryQFT.Preprocessing.Wired
