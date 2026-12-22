import HexagonV2.Expansion.Series
import HexagonV2.Factorial.Contract

/-!
# Counting each Taylor factor once

The join of a rank and a slot is a position in the list of one group.
A valid route covers exactly the positions below its degree.
-/

noncomputable section
namespace HexagonV2.Expansion
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT.Preprocessing.Wired
open UnitaryQFT.Preprocessing.Wired.Multiplicity UnitaryQFT.Preprocessing.Wired.Select
open HexagonV2.Factorial
open scoped Classical

variable {p g L n q j m a b k t u v H : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport UnitaryQFT.Preprocessing.Wired.Sampling
variable {x J d : Counts g p} {addr : Labels g n p} {A : Type}


abbrev Sheet (n H : ℕ) (A : Type) := Fin n → Fin H → A

def owner (x : Counts g p) (addr : Labels g n p) (i : Fin n) (j : Fin H) : Option (Fin g) :=
  match addr i with
  | none => none
  | some (r,k) => if r.val*H+j.val < (x k).val then some k else none

theorem sufficient (hs : Sized H x J d) (hp : 0 < H) (i : Fin g) :
    max (x i).val (J i).val ≤ (d i).val * H := by
  rw [hs]
  let a := max (x i).val (J i).val
  have hh := Nat.mod_add_div (a+H-1) H
  have hl := Nat.mod_lt (a+H-1) hp
  rw [mul_comm]
  change a ≤ H*((a+H-1)/H)
  omega

theorem located (C : Coverage H x addr) (i : Fin g) (j : Fin (x i).val) :
    owner x addr (C.read i j).1 (C.read i j).2 = some i := by
  obtain ⟨r,hr,he⟩ := C.sound i j
  simp [owner,hr,he,j.isLt]

theorem outside (C : Coverage H x addr) (z : Fin n × Fin H)
    (hz : z ∉ Set.range C.embedding) : owner x addr z.1 z.2 = none := by
  rcases z with ⟨i,j⟩
  cases hh : addr i with
  | none => simp [owner,hh]
  | some y =>
    obtain ⟨r,k⟩ := y
    have he : ¬ r.val*H+j.val < (x k).val := by
      intro h
      exact hz ⟨⟨k,_,h⟩,C.unique k ⟨_,h⟩ r i j hh rfl⟩
    simp [owner,hh,he]

theorem products {M : Type} [CommMonoid M] (C : Coverage H x addr)
    (f : Fin g → M) :
    (∏ i : Fin n, ∏ a : Fin H, ((owner x addr i a).map f).getD 1) =
      ∏ k, f k ^ (x k).val := by
  let L := fun w : (Σ k, Fin (x k).val) => f w.1
  let R := fun z : Fin n × Fin H => ((owner x addr z.1 z.2).map f).getD 1
  have h : (∏ w, L w) = ∏ z, R z := by
    refine Fintype.prod_of_injective C.embedding C.embedding.injective L R ?_ ?_
    · intro z hz; simp [R,outside C z hz]
    · rintro ⟨i,a⟩
      change f i = ((owner x addr (C.read i a).1 (C.read i a).2).map f).getD 1
      rw [located]; rfl
  simpa [R,L,Fintype.prod_sigma,Fintype.prod_prod_type] using h.symm

def useAt (a : Meta p) (j : Fin H) := decide (primary a.2.2 j)

theorem is_used (x J : Counts g p) (addr : Labels g n p) (i : Fin n) (j : Fin H) :
    useAt (describe x J addr i) j = (owner x addr i j).isSome := by
  cases h : addr i with
  | none => simp [useAt,describe,h,primary,position,owner]
  | some v =>
    obtain ⟨r,k⟩ := v
    unfold useAt
    simp [describe,h,primary,position,owner]
    split <;> simp_all

theorem num_used (C : Coverage H x addr) :
    (∑ i : Fin n, ∑ j : Fin H, (owner x addr i j).isSome.toNat) = degree x := by
  let R := fun z : Fin n × Fin H => (owner x addr z.1 z.2).isSome.toNat
  have he : (∑ _ : (Σ k, Fin (x k).val), (1:ℕ)) = ∑ z, R z := by
    refine Fintype.sum_of_injective C.embedding C.embedding.injective (fun _ => 1) R ?_ ?_
    · intro z hz; simp [R,outside C z hz]
    · rintro ⟨i,a⟩
      change 1 = (owner x addr (C.read i a).1 (C.read i a).2).isSome.toNat
      rw [located]; rfl
  simpa only [R,Fintype.card_sigma,Fintype.sum_prod_type,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,degree,values] using he.symm

def evalAt (f : Fin g → A → ℂ) (i : Option (Fin g)) (a : A) :=
  ((i.map fun k => f k a).getD (1:ℂ))

def factors (x : Counts g p) (addr : Labels g n p)
    (f : Fin g → A → ℂ) (z : Sheet n H A) :=
  ∏ i : Fin n, ∏ a : Fin H, evalAt f (owner x addr i a) (z i a)

theorem avg_factors [Fintype A] [Nonempty A] (C : Coverage H x addr) (f : Fin g → A → ℂ) :
    avg (factors (H:=H) x addr f) = ∏ k, avg (f k) ^ (x k).val := by
  let w := fun i j => evalAt f (owner x addr i (j:Fin H))
  rw [show factors (H:=H) x addr f = (fun z : Sheet n H A =>
    ∏ i : Fin n, ∏ j : Fin H, w i j (z i j)) from rfl,
    Lottery.avg_prod (X:=fun _ => Fin H → A) (fun i z => ∏ j : Fin H, w i j (z j)),
    ← products C (fun k => avg (f k))]
  refine prod_congr rfl fun i _ => ?_
  rw [Lottery.avg_prod (X:=fun _ => A) (w i)]
  refine prod_congr rfl fun j _ => ?_
  unfold w
  cases owner x addr i j
  · exact avg_constant _
  · rfl

end HexagonV2.Expansion
