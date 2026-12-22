import HexagonV2.Lookup.Shape

/-!
# Selecting and checking all block payloads in parallel

The same tuple of input wires provides the sort headers and the
selector inputs. Each use only rearranges these wires and reads
the relevant fields.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open UnitaryQFT.Preprocessing.Wired.Compact

theorem indexBlocks_cost (h : Shape q d n u) :
    Cost (volume n d u) (u+1) 18 (indexBlocks (q:=q) (d:=d)) := by
  have he := (Computes.const (Segments q d) (fun i : Fin (2^q) => label i)).fork
    (Computes.copy (Segments q d))
  apply Cost.of_comp (he.output (split_layout _ _ _).symm)
  · have hc := (Nat.mul_le_mul_left (2^q) (by omega : q ≤ q+2)).trans h.counts
    have hl := h.table
    simp only [Segments,width_array,width_word,Fintype.card_fin]
    omega
  · omega

theorem choicePins_cost (h : Shape q d n u) :
    Cost (volume n d u) (u+1) 100 (choicePins (q:=q) (d:=d) (n:=n)) := by
  have he := ((pin_cost (Probe d)).rows (Fin n)).onFirst
    (Fin n → Word (q+1) × Headers q d)
  apply Cost.of_comp he
  · simp only [Probe,width_prod,width_word,width_bool,Fintype.card_fin]
    have hh := Nat.mul_le_mul_left n (by have := h.d_le; omega : d+1+1 ≤ 2*(u+1))
    have ht := Shape.small n d u
    ring_nf at hh ht ⊢
    omega
  · rw [width_prod,width_word,width_bool]
    have := (round_length (d+1)).2
    have := h.d_le
    omega

abbrev PairInput (q d : ℕ) :=
  (Bool × Word (q+1) × Word q × Word (2^d)) × Probe d

def grouped (z : Copies q d n × Choices n d) : Fin n → PairInput q d :=
  fun i => ((z.1.1 i,z.1.2 i),z.2 i)

def whole (q d n : ℕ) : (Copies q d n × Choices n d) ≃ (Fin n → PairInput q d) :=
  (((splitRows (Fin n) Bool (Word (q+1) × Headers q d)).symm.prodCongr (Equiv.refl _))).trans
    (splitRows _ _ _).symm

theorem whole_layout (q d n : ℕ) : Wiring (whole q d n) :=
  (((split_layout _ _ _).symm.prod (Wiring.refl _))).trans (split_layout _ _ _).symm

private def selectHead (A B C D E : Type) : ((A × B × C × D) × E) ≃ ((A × C × B × E) × D) where
  toFun z := ((z.1.1,(z.1.2.2.1,(z.1.2.1,z.2))),z.1.2.2.2)
  invFun z := ((z.1.1,(z.1.2.2.1,(z.1.2.1,z.2))),z.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem selectHead_layout (A B C D E : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg E] :
    Wiring (selectHead A B C D E) := by
  rintro ((k|(k|(k|k)))|k)
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

private def selectData (A B C D E : Type) : ((A × B × C × D) × E) ≃ ((A × E × D) × B × C) where
  toFun z := ((z.1.1,(z.2,z.1.2.2.2)),(z.1.2.1,z.1.2.2.1))
  invFun z := ((z.1.1,(z.2.1,(z.2.2,z.1.2.2))),z.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem selectData_layout (A B C D E : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg E] :
    Wiring (selectData A B C D E) := by
  rintro ((k|(k|k))|(k|k))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩


theorem fillRows_cost (ht : Mux t) (h : Shape q d n u) :
    Cost (volume n d u) (u+1) (t+50) (fillRows (q:=q) (d:=d) (n:=n)) := by
  let R := Word q × Word (q+1) × Probe d
  have hw : width R ≤ u := by
    have := h.short
    simp only [R,Probe,width_prod,width_word,width_bool]
    omega
  have hp := (Pick.fst (Cell R) (Word (2^d))).compute.input
    (selectHead_layout Bool (Word (q+1)) (Word q) (Word (2^d)) (Probe d))
  have hs := ((hp.rows (Fin n)).input (whole_layout q d n)).seq (trim_cost ht R n)
  apply Cost.of_comp hs
  · rw [Fintype.card_fin,width_prod,width_bool]
    have hm := (Nat.mul_le_mul_left n (Nat.add_le_add_right hw 1)).trans (Shape.small n d u)
    have hc := Nat.mul_le_mul_left t hm
    ring_nf at hm hc ⊢
    omega
  · have hm := Nat.add_le_add_right ((round_length (width R)).2.trans hw) 1
    have hc := Nat.mul_le_mul_left t hm
    ring_nf at hm hc ⊢
    omega

private def toDigit (A B C D : Type) : (A × (B × C) × D) ≃ ((B × D) × A × C) where
  toFun z := ((z.2.1.1,z.2.2),(z.1,z.2.1.2))
  invFun z := (z.2.1,((z.1.1,z.2.2),z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toDigit_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (toDigit A B C D) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr k)),fun _ => rfl⟩

theorem bitTest_cost :
    ∃ c : ℕ, ∀ d : ℕ, Computes (bitTest (d:=d)) (c*2^d) (c*(d+1)) := by
  obtain ⟨c,hc⟩ := readDigit_cost
  obtain ⟨t,ht⟩ := Local.boolean (fun z : Bool × Bool × Bool => !z.2.1 || decide (z.1 = z.2.2))
  refine ⟨c+t+20,fun d => ?_⟩
  have he := ((hc d).tensor (Computes.copy (Bool × Bool))).input
    (toDigit_layout Bool (Word d) Bool (Word (2^d)))
  apply (he.seq ht).mono
  · have hh : 0 < 2^d := by positivity
    have := Nat.le_mul_of_pos_right t hh
    rw [width_prod,width_bool,add_mul (c+t),add_mul c]
    omega
  · ring_nf
    omega

theorem gather_cost :
    ∃ c : ℕ, ∀ q d n : ℕ, Computes
      (fun z : Copies q d n × Choices n d =>
        fun i => bitTest (z.1.1 i,z.2 i,(z.1.2 i).2.2))
      (c*(n*2^d)) (c*(d+1)) := by
  obtain ⟨c,hc⟩ := bitTest_cost
  refine ⟨c,fun q d n => ?_⟩
  have h := ((hc d).onFirst (Word (q+1) × Word q)).input
    (selectData_layout Bool (Word (q+1)) (Word q) (Word (2^d)) (Probe d))
  have he := (h.rows (Fin n)).input (whole_layout q d n)
  rw [Fintype.card_fin,mul_left_comm n] at he
  exact he

end HexagonV2.Lookup
