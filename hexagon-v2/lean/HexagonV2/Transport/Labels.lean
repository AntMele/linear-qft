import HexagonV2.Transport.Contract

/-!
# Accounting for repeated rows

The sum identities count labeled records with multiplicity. Applying
them after substituting payloads gives the corresponding identities on
the actual output registers.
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

variable {T : Type} [AddCommMonoid T] {x : Counts m p} {v : Marks m}
  {addr : Labels m n p} {sel : Fin n → Option (Fin m)}

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem rows_weight (addr : Fin n → Option I) (y : I → A) (f : A → T) :
    Replicate.weight (rows addr y) f =
      ∑ j, ((addr j).map (fun i => f (y i))).getD 0 := by
  refine sum_congr rfl fun j _ => ?_
  cases e : addr j <;> simp [e,rows]

omit [Fintype A] [DecidableEq A] in
theorem Requested.copies (h : Requested x addr) (y : Fin m → A) :
    Replicate.Copies (load x y) (ranked addr y) := by
  intro T _ f
  rw [ranked,rows_weight,h]
  simp [Replicate.ordered,Replicate.amount,load]

omit [Fintype A] [DecidableEq A] in
theorem Packed.weight (h : Packed v sel) (y : Fin m → A) (f : A → T) :
    Replicate.weight (rows sel y) f = Replicate.weight (v,y) f := by
  rw [rows_weight,h]
  rfl

theorem Requested.card (h : Requested x addr) :
    (support (fun j => (addr j).isSome)).card = total x := by
  simpa [ranked,rows,Replicate.total,Replicate.amount,load,total] using
    Replicate.Copies.card (h.copies fun _ => ())

theorem Packed.card (h : Packed v sel) :
    (support (fun j => (sel j).isSome)).card = (support v).card := by
  simpa only [Replicate.weight_card] using h.weight (fun _ => ()) (fun _ => (1:ℕ))

theorem Requested.count (h : Requested x addr) (r : Word p) (i : Fin m) :
    (univ.filter fun j => addr j = some (r,i)).card = if r.val < (x i).val then 1 else 0 := by
  let f := fun z : Word p × Fin m => if z=(r,i) then 1 else (0:ℕ)
  have he : (univ.filter fun j => addr j = some (r,i)).card =
      ∑ j, ((addr j).map f).getD 0 := by
    trans ∑ j, if addr j = some (r,i) then 1 else (0:ℕ)
    · simp
    refine sum_congr rfl fun j _ => ?_
    cases e : addr j <;> simp [f]
  rw [he,h,sum_eq_single_of_mem i (mem_univ i)]
  · have eq (s : ℕ) (hs : s ∈ range (x i).val) : (s:Word p) = r ↔ s = r.val := by
      have hl := (mem_range.mp hs).trans (ZMod.val_lt (x i))
      exact ⟨fun h => by simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hl] using congrArg ZMod.val h,
        fun h => by rw [h,ZMod.natCast_zmod_val]⟩
    trans ∑ s ∈ range (x i).val, if s = r.val then 1 else (0:ℕ)
    · exact sum_congr rfl fun s hs => by simp [f,eq s hs]
    · simp
  · intro j _ hj
    simp [f,hj]

end HexagonV2.Transport
