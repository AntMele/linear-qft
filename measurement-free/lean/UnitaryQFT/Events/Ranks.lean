import UnitaryQFT.Events.Average

/-! Number the three factors of each row consecutively. Replicating a factor once per required sample gives a bijection with the occupied output slots. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Job (s t : ℕ) := Grid s t × Bool
abbrev Jobs (n p s t : ℕ) := Replicate.Data n p (Job s t)
abbrev Request (m : ℕ) := Fin (m*3)
abbrev Address (m n : ℕ) := Request m → ℕ → Fin n

def addr (i : Fin m) (j : Fin 3) : Request m := finProdFinEquiv (i,j)
def job (x : Boxes m s t) (i : Fin m) (j : Fin 3) : Job s t := (x i,decide (j = 2))

def send (p : ℕ) (x : Boxes m s t) (y : Form m (s+t)) : Jobs (m*3) p s t :=
  (fun _ => true,fun r =>
    let ij := finProdFinEquiv.symm r
    ((size (tickets (y ij.1) ij.2):Word p),job x ij.1 ij.2))

theorem send_read (x : Boxes m s t) (y : Form m (s+t)) (i : Fin m) (j : Fin 3) :
    (send p x y).2 (addr i j) = ((size (tickets (y i) j):Word p),job x i j) := by
  simp only [addr,send,Equiv.symm_apply_apply]

theorem send_size (hk : s+t < p) (x : Boxes m s t) (y : Form m (s+t)) (i : Fin m) (j : Fin 3) :
    Replicate.amount (send p x y) (addr i j) = size (tickets (y i) j) := by
  rw [Replicate.amount,send_read]
  have hw (a : Ticket (s+t)) : size a < 2^p := by
    rw [size_val]
    exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) hk)
  simp [send,ZMod.val_natCast_of_lt (hw _)]

theorem send_total (hk : s+t < p) (x : Boxes m s t) (y : Form m (s+t)) :
    Replicate.total (send p x y) = need y := by
  rw [Replicate.total,←finProdFinEquiv.sum_comp,Fintype.sum_prod_type,need]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => send_size hk _ _ _ _

variable {x : Boxes m s t} {y : Form m (s+t)} {v : Jobs n p s t} {a : Address m n}

def fetch (y : Form m k) (a : Address m n) (z : Fin n → D) :
    MatrixOf y D := fun i j l => z (a (addr i j) l.val)

def rank (a : Address m n) (z : Rank y) := a (addr z.1 z.2.1) z.2.2.val

variable (hk : s+t < p) (ha : Gather.Maps (send p x y) v a)
  (hv : Replicate.Copies (send p x y) v)

include hk ha in
theorem live_rank (z : Rank y) : v.1 (rank a z) = true :=
  ha.live _ _ (by rw [send_size hk]; exact z.2.2.isLt)

def place (hk : s+t < p) (ha : Gather.Maps (send p x y) v a) (z : Rank y) :
    Compact.Active v.1 := ⟨rank a z,live_rank hk ha z⟩

include hk ha hv in
theorem place_bij : Function.Bijective (place hk ha) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ he
    obtain ⟨hi,hl⟩ := ha.distinct (addr i j) l.val (addr i' j') l'.val
      (by rw [send_size hk]; exact l.isLt) (by rw [send_size hk];exact l'.isLt)
      (congrArg Subtype.val he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hi)
    rw [Fin.ext hl]
  · simp only [Rank,Fintype.card_sigma,Fintype.card_fin,Compact.Active,Fintype.card_subtype]
    exact ((Replicate.Copies.card hv).trans (send_total hk x y)).symm

end Events

end UnitaryQFT.Preprocessing.Wired
