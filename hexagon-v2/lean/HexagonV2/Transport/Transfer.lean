import HexagonV2.Transport.Round

/-!
# Moving wide records through a board

Once each bit of each port control has its own copy, all bit planes
can be moved independently in constant depth. The Boolean formula
also specifies the result of a collision on rejected branches.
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

def pass (a : Ports m n d) (x : Fin m → Bool × (Fin d → Bool)) (j : Fin n) : Bool :=
  decide (∃ i l, a i l = j ∧ (x i).2 l = true ∧ (x i).1 = true)

theorem pass_cost (hc : Neighbors (Bool × (Fin d → Bool)) Bool (d+b) c)
    (a : Ports m n d) (ha : Thin a b) :
    Computes (pass a) (c*(m+n)) c := by
  have hh := hc (Fin m) (Fin n) (graph a).row (pass a)
    (fun j => (ha j).trans (Nat.le_add_left _ _))
    (fun i => (row_bound a i).trans (Nat.le_add_right _ _))
  simp only [Fintype.card_fin] at hh
  apply hh
  intro x y j h
  apply Bool.eq_iff_iff.mpr
  simp only [pass,decide_eq_true_eq]
  constructor
  · rintro ⟨i,l,he,hp,hx⟩
    rw [h i ((row_col ..).mpr ((memCol ..).mpr ⟨l,he⟩))] at hp hx
    exact ⟨i,l,he,hp,hx⟩
  · rintro ⟨i,l,he,hp,hx⟩
    rw [← h i ((row_col ..).mpr ((memCol ..).mpr ⟨l,he⟩))] at hp hx
    exact ⟨i,l,he,hp,hx⟩

abbrev Wide (m d : ℕ) (A : Type) [Reg A] := Pos A → Pins m d

def transmit (a : Ports m n d) (z : (Fin m → A) × Wide m d A) (j : Fin n) : A :=
  Reg.enc.symm fun t => pass a (fun i => (atBit (z.1 i) t,z.2 t i)) j

omit [Fintype A] [DecidableEq A] in
theorem transmit_bit (a : Ports m n d) (z : (Fin m → A) × Wide m d A)
    (j : Fin n) (t : Pos A) :
    atBit (transmit a z j) t = true ↔
      ∃ i l, a i l = j ∧ z.2 t i l = true ∧ atBit (z.1 i) t = true := by
  simp only [transmit,atBit,Equiv.apply_symm_apply,pass,decide_eq_true_eq]

omit [Fintype A] [DecidableEq A] in
theorem planes_layout (m : ℕ) (A : Type) [Reg A] :
    Wiring ((Equiv.arrowCongr (Equiv.refl (Fin m)) (Reg.enc (A:=A))).trans
      (flip _ _ _)) :=
  (each_layout (bits_layout A) _).trans (flip_layout _ _ _)

omit [Fintype A] in
theorem transmit_cost (hc : Neighbors (Bool × (Fin d → Bool)) Bool (d+b) c)
    (a : Ports m n d) (ha : Thin a b) :
    Computes (transmit (A:=A) a) (width A*(c*(m+n))) c := by
  have hw := (planes_layout m A).prod (Wiring.refl (Wide m d A))
  have hs := ((pass_cost hc a ha).input (split_layout _ _ _).symm).rows (Pos A)
  have he := (hs.input (hw.trans (split_layout _ _ _).symm)).output (planes_layout n A).symm
  exact he.change fun _ => rfl

theorem wide_cost (m d : ℕ) (A : Type) [Reg A] :
    Computes (fun z : Pins m d => fun _ : Pos A => z) (m*d*(46*(width A+1)))
      (27*(Nat.clog 2 (width A)+1)) := by
  have hw := fan (Pos A) (Pins m d)
  simp only [Pins,width_array,width_bool,Fintype.card_fin,mul_one] at hw
  exact hw

end HexagonV2.Transport
