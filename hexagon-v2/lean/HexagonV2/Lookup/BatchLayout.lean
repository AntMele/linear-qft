import HexagonV2.Lookup.Combined

/-!
# Preparing the two arrays of requests

An independent flag on each slot selects its local or global table.
A wire permutation flattens the global requests. The population test
uses the resulting live bits.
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

variable {h v : ℕ}

def batchSize (n v u : ℕ) := n*2^v+2^u

structure BatchShape (n h v u : ℕ) : Prop where
  local_le : v ≤ u
  count : n*2^h*(u+1) ≤ 2^u

theorem BatchShape.slots (s : BatchShape n h v u) : n*2^h ≤ 2^u :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < u+1)).trans s.count

theorem BatchShape.scale (s : BatchShape n h v u) :
    Scale (batchSize n v u) (u+1) := by
  refine ⟨by unfold batchSize; positivity,by omega,?_⟩
  have hn := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^h)).trans s.slots
  have hl := Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide : 0 < 2) s.local_le)
  have he := Nat.le_mul_of_pos_left (2^u) (by positivity : 0 < 2^u)
  apply (Nat.add_le_add hl he).trans
  rw [← mul_two,← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem data_width (n v u : ℕ) :
    width (Data n v u) ≤ 1*batchSize n v u := by
  simp [Data,batchSize]

theorem BatchShape.input (s : BatchShape n h v u) :
    width (Batch n h v u) ≤ 2*batchSize n v u := by
  have hh := Nat.mul_le_mul_left (n*2^h)
    (by have := s.local_le; omega : 1+(1+(v+u)) ≤ 2*(u+1))
  simp only [Batch,Slot,width_array,Fintype.card_fin,width_prod,width_word,width_bool]
  rw [← mul_assoc]
  apply hh.trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (s.count.trans (Nat.le_add_left _ _))

def localSlot (z : Slot v u) : Cell (Word v × Bool) :=
  (z.1 && !z.2.1,z.2.2.1,true)

def globalSlot (z : Slot v u) : Cell (Word u × Bool) :=
  (z.1 && z.2.1,z.2.2.2,true)

theorem localSlot_cost :
    ∃ c : ℕ, ∀ v u : ℕ, Computes (localSlot (v:=v) (u:=u)) (c*(v+1)) c := by
  obtain ⟨a,ha⟩ := Local.boolean (fun z : Bool × Bool => z.1 && !z.2)
  refine ⟨a+20,fun v u => ?_⟩
  have ht := (Pick.fst (Word v) (Word u)).compute.fork (Computes.const _ true)
  have he := (ha.tensor ht).input (Wiring.assoc _ _ _).symm
  exact he.mono (by rw [width_word,width_bool]; ring_nf; omega) (by omega)

theorem globalSlot_cost :
    ∃ c : ℕ, ∀ v u : ℕ, Computes (globalSlot (v:=v) (u:=u)) (c*(u+1)) c := by
  obtain ⟨a,ha⟩ := Local.combine
  refine ⟨a+20,fun v u => ?_⟩
  have ht := (Pick.snd (Word v) (Word u)).compute.fork (Computes.const _ true)
  have he := (ha.tensor ht).input (Wiring.assoc _ _ _).symm
  exact he.mono (by rw [width_word,width_bool]; ring_nf; omega) (by omega)

def flatten (A : Type) (n m : ℕ) : (Fin n → Fin m → A) ≃ (Fin (n*m) → A) where
  toFun x j := x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun x i j := x (finProdFinEquiv (i,j))
  left_inv x := by simp
  right_inv x := funext fun j => congrArg x (finProdFinEquiv.apply_symm_apply j)

theorem flatten_layout (A : Type) [Reg A] (n m : ℕ) : Wiring (flatten A n m) := by
  rintro ⟨i,p⟩
  let j := (finProdFinEquiv (m:=n) (n:=m)).symm i
  exact ⟨(j.1,j.2,p),fun _ => rfl⟩

theorem nearby_cost :
    ∃ c : ℕ, ∀ {n h v u : ℕ}, BatchShape n h v u →
      Cost (batchSize n v u) (u+1) c (nearby (n:=n) (h:=h) (v:=v) (u:=u)) := by
  obtain ⟨a,ha⟩ := localSlot_cost
  refine ⟨a,fun {n h v u} s => ?_⟩
  apply Cost.of_comp (((ha v u).rows (Fin (2^h))).rows (Fin n))
  · rw [Fintype.card_fin,Fintype.card_fin,← mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _
      (((Nat.mul_le_mul_left _ (Nat.add_le_add_right s.local_le 1)).trans s.count).trans
        (Nat.le_add_left _ _))
  · exact Nat.le_mul_of_pos_right _ (by omega)

theorem distant_cost :
    ∃ c : ℕ, ∀ {n h v u : ℕ}, BatchShape n h v u →
      Cost (batchSize n v u) (u+1) c (distant (n:=n) (h:=h) (v:=v) (u:=u)) := by
  obtain ⟨a,ha⟩ := globalSlot_cost
  refine ⟨a,fun {n h v u} s => ?_⟩
  apply Cost.of_comp (((ha v u).rows (Fin (n*2^h))).input (flatten_layout _ _ _))
  · rw [Fintype.card_fin,mul_left_comm]
    exact Nat.mul_le_mul_left _ (s.count.trans (Nat.le_add_left _ _))
  · exact Nat.le_mul_of_pos_right _ (by omega)

theorem capacity_cost :
    ∃ c : ℕ, ∀ {n h v u : ℕ}, BatchShape n h v u → ∀ k : ℕ,
      Cost (batchSize n v u) (u+1) c
        (fun x : Batch n h v u => decide (globals x ≤ 2^k)) := by
  obtain ⟨a,ha⟩ := distant_cost
  obtain ⟨t,ht⟩ := threshold_cost
  refine ⟨?c,fun {n h v u} s k => ?_⟩
  swap
  have he := (limit_population ht (Probe u) s.slots (2^k)).rebase
    (Nat.le_add_left (2^u) (n*2^v)) le_rfl
  exact (ha s).seq he

end HexagonV2.Lookup
