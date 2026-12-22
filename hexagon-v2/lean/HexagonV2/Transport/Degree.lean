import UnitaryQFT.Replicate.Produce
import HexagonV2.Switch.Fanout
import HexagonV2.Arithmetic.Matching
import HexagonV2.Physical.Tables

/-!
# Constant-degree Boolean layers

Give each input a different copy for every incident edge and give each
output one slot for each of its neighbors. This reduces one layer to
a disjoint selection followed by independent truth tables.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def flip (I J A : Type) : (I → J → A) ≃ (J → I → A) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem flip_layout (I J A : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Reg A] : Wiring (flip I J A) :=
  fun i => ⟨(i.2.1,i.1,i.2.2),fun _ => rfl⟩

theorem curry_layout (I J A : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Reg A] : Wiring (Equiv.curry I J A) :=
  fun i => ⟨((i.1,i.2.1),i.2.2),fun _ => rfl⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem each_layout {e : A ≃ B} (h : Wiring e) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Equiv.arrowCongr (Equiv.refl I) e) := by
  rintro ⟨i,j⟩
  obtain ⟨k,hk⟩ := h j
  exact ⟨(i,k),fun x => hk (x i)⟩

theorem fan (I A : Type) [Fintype I] [DecidableEq I] [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun x : A => fun _ : I => x) (width A*(46*(Fintype.card I+1)))
      (27*(Nat.clog 2 (Fintype.card I)+1)) := by
  have hh := ((((Switch.fanout (Fintype.card I)).output
    (turn_layout (Fintype.equivFin I) Bool).symm).rows (Pos A)).input (bits_layout A)).output
    ((flip_layout _ _ _).trans (each_layout (bits_layout A).symm I))
  apply hh.change
  intro x
  funext i
  exact Reg.enc.symm_apply_apply x

def assignee (S : J → Finset I) (r : J → I → Fin (d+1)) (j : J) (t : Fin (d+1)) :
    Option I :=
  if h : ∃ i ∈ S j, r j i = t then some h.choose else none

omit [DecidableEq J] [Fintype J] [Fintype I] [DecidableEq I] in
theorem assigned {S : J → Finset I} {r : J → I → Fin (d+1)} {j : J} {t : Fin (d+1)}
    {i : I} (h : assignee S r j t = some i) : i ∈ S j ∧ r j i = t := by
  unfold assignee at h
  split at h
  · rename_i ht
    rw [← Option.some.inj h]
    exact ht.choose_spec
  · contradiction

omit [DecidableEq J] [Fintype J] [Fintype I] [DecidableEq I] in
theorem has_assignee {S : J → Finset I} {r : J → I → Fin (d+1)} {j : J} {i : I}
    (hr : ∀ j, ∀ i ∈ S j, ∀ i' ∈ S j, r j i = r j i' → i = i')
    (hi : i ∈ S j) : assignee S r j (r j i) = some i := by
  unfold assignee
  split
  · rename_i ht
    exact congrArg some (hr j _ ht.choose_spec.1 _ hi ht.choose_spec.2)
  · rename_i h
    exact False.elim (h ⟨i,hi,rfl⟩)

def localRead (S : J → Finset I) (r : J → I → Fin (d+1)) (x : I → A) (j : J)
    (t : Fin (d+1)) : A := ((assignee S r j t).map x).getD (zeros A)

def cable (S : J → Finset I) (r : J → I → Fin (d+1)) (q : I → J → Fin (d+1))
    (p : J × Fin (d+1)) : Option (I × Fin (d+1)) :=
  (assignee S r p.1 p.2).map (fun i => (i,q i p.1))

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] in
theorem cable_injective {S : J → Finset I} (r : J → I → Fin (d+1))
    {q : I → J → Fin (d+1)}
    (hq : ∀ i j j', i ∈ S j → i ∈ S j' → q i j = q i j' → j=j') :
    ∀ j j' i, cable S r q j = some i → cable S r q j' = some i → j=j' := by
  rintro ⟨j,t⟩ ⟨j',t'⟩ ⟨i,u⟩ hj hj'
  simp only [cable,Option.map_eq_some_iff,Prod.mk.injEq] at hj hj'
  obtain ⟨_,h,rfl,rfl⟩ := hj
  obtain ⟨_,h',e,e'⟩ := hj'
  subst e
  have a := assigned h
  have b := assigned h'
  have hj := hq _ _ _ a.1 b.1 e'.symm
  subst j'
  exact Prod.ext rfl (a.2.symm.trans b.2)

theorem gather {S : J → Finset I} (r : J → I → Fin (d+1))
    {q : I → J → Fin (d+1)}
    (hq : ∀ i j j', i ∈ S j → i ∈ S j' → q i j = q i j' → j=j') :
    Computes (localRead (A:=A) S r)
      (Fintype.card I*(width A*(46*(d+2))) + 10*(Fintype.card J*(d+1)*width A))
      (27*(Nat.clog 2 (d+1)+1)+9) := by
  have hh := ((fan (Fin (d+1)) A).rows I).output (curry_layout I _ _).symm
  have ht := ((Pick.cells A (cable S r q) (cable_injective r hq)).compute).output
    (curry_layout J _ _)
  have he := hh.seq ht
  simp only [width_array,Fintype.card_prod,Fintype.card_fin] at he
  apply he.change
  intro x
  funext j t
  change ((cable S r q (j,t)).map (fun p => x p.1)).getD (zeros A) = _
  cases e : assignee S r j t <;> simp [e,cable,localRead]

def Neighbors (A B : Type) [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (d c : ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : J → Finset I) (f : (I → A) → J → B),
    (∀ j, (S j).card ≤ d) →
    (∀ i, (univ.filter fun j => i ∈ S j).card ≤ d) →
    (∀ x y j, (∀ i ∈ S j, x i = y i) → f x j = f y j) →
    Computes f (c * (Fintype.card I+Fintype.card J)) c

theorem neighbors (A B : Type) [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (d : ℕ) : ∃ c, Neighbors A B d c := by
  obtain ⟨u,hu⟩ := table_budget (Fin (d+1) → A) B
  refine ⟨width A*(46*(d+2))+10*((d+1)*width A)+27*(Nat.clog 2 (d+1)+1)+9+u,?_⟩
  intro I J _ _ _ _ S f hrow hcol hm
  choose r hr using fun j => Arithmetic.numbers _ (hrow j)
  choose q hq using fun i => Arithmetic.numbers _ (hcol i)
  have hq' : ∀ i j j', i ∈ S j → i ∈ S j' → q i j = q i j' → j=j' := by
    intro i j j' hij hij'
    exact hq i j (by simp [hij]) j' (by simp [hij'])
  let t (j : J) (v : Fin (d+1) → A) := f (fun i => v (r j i)) j
  have hs := (gather (A:=A) r hq').seq (hu J t)
  refine (hs.mono (by ring_nf; omega) (by omega)).change ?_
  intro x
  funext j
  apply hm
  intro i hi
  simp [localRead,has_assignee hr hi]

end HexagonV2.Transport
