import HexagonV2.Transport.Contract
import HexagonV2.Transport.Degree

/-!
# Computing all first-free ports for one board

One round counts only the active neighbors at each receiver. Each
sender obtains those flags and hence its decision from constant-size
tables. The graph degrees bound both directions of data dependence.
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

abbrev Pins (m d : ℕ) := Fin m → Fin d → Bool

def Thin (a : Ports m n d) (b : ℕ) := ∀ j, ((graph a).row j).card ≤ b

def wires (a : Ports m n d) (k : ℕ) (x : Marks m) : Pins m d :=
  fun i l => paths a k x (i,l)

def replies (a : Ports m n d) (x : Marks n) : Pins m d := fun i l => x (a i l)

def poll (a : Ports m n d) (x : Marks m) : Marks m × Pins m d :=
  (rest a x, first a x)

def decidePorts (x : Bool × (Fin d → Bool)) : Bool × (Fin d → Bool) :=
  (x.1 && !decide (∃ l, x.2 l = true),
   fun l => x.1 && x.2 l && decide (∀ q : Fin d, q < l → x.2 q = false))

theorem left_degree (a : Ports m n d) (i : Fin m) : ((graph a).col i).card ≤ d := by
  exact card_image_le.trans (card_univ.trans (Fintype.card_fin _)).le

theorem row_col (a : Ports m n d) (j : Fin n) (i : Fin m) :
    i ∈ (graph a).row j ↔ j ∈ (graph a).col i := by simp [Decoder.Graph.row]

theorem row_bound (a : Ports m n d) (i : Fin m) :
    (univ.filter fun j => i ∈ (graph a).row j).card ≤ d := by
  exact (card_le_card (fun j hj => (row_col a j i).mp (mem_filter.mp hj).2)).trans
    (left_degree a i)

theorem free_cost (hc : Neighbors Bool Bool (d+b) c) (a : Ports m n d) (ha : Thin a b) :
    Computes (free a) (c * (m+n)) c := by
  have hh := hc (Fin m) (Fin n) (graph a).row (free a)
    (fun j => (ha j).trans (Nat.le_add_left _ _))
    (fun i => (row_bound a i).trans (Nat.le_add_right _ _))
  simp only [Fintype.card_fin] at hh
  apply hh
  intro x y j hxy
  have he : support x ∩ (graph a).row j = support y ∩ (graph a).row j := by
    ext i
    by_cases h : i ∈ (graph a).row j
    · simp [h,hxy i h]
    · simp [h]
  simp only [free,he]

theorem replies_cost (hc : Neighbors Bool (Fin d → Bool) (d+b) c)
    (a : Ports m n d) (ha : Thin a b) :
    Computes (replies a) (c * (m+n)) c := by
  have hh := hc (Fin n) (Fin m) (graph a).col (replies a)
    (fun i => (left_degree a i).trans (Nat.le_add_right _ _))
    (fun j => (ha j).trans (Nat.le_add_left _ _))
  simp only [Fintype.card_fin,add_comm n m] at hh
  apply hh
  intro x y i hxy
  exact funext fun l => hxy _ ((memCol ..).mpr ⟨l,rfl⟩)

def Poller (d b c : ℕ) : Prop :=
  ∀ {m n} (a : Ports m n d), Thin a b → Computes (poll a) (c*(m+n)) c

theorem poller (d b : ℕ) : ∃ c, Poller d b c := by
  obtain ⟨u,hu⟩ := neighbors Bool Bool (d+b)
  obtain ⟨v,hv⟩ := neighbors Bool (Fin d → Bool) (d+b)
  obtain ⟨w,hw⟩ := Local.of_fun (decidePorts (d:=d))
  refine ⟨u+v+w+9,?_⟩
  intro m n a ha
  have hs := ((Computes.copy (Marks m)).fork
    ((free_cost hu a ha).seq (replies_cost hv a ha)))
  have ht := ((hw.rows (Fin m)).input
    (split_layout _ _ _).symm).output (split_layout _ _ _)
  have he := hs.seq ht
  simp only [Marks,width_array,width_bool,Fintype.card_fin] at he
  exact (he.mono (by ring_nf; omega) (by omega)).change (fun _ => rfl)

def PathsCost (d b c : ℕ) : Prop :=
  ∀ {m n} (a : Ports m n d), Thin a b → ∀ k,
    Computes (wires a k) (c*(m+n)*(k+1)) (c*(k+1))

theorem paths_cost (d b : ℕ) : ∃ c, PathsCost d b c := by
  obtain ⟨u,hu⟩ := poller d b
  obtain ⟨v,hv⟩ := Local.of_fun (fun z : (Fin d → Bool) × (Fin d → Bool) =>
    fun l => z.1 l || z.2 l)
  refine ⟨u+v+10*d+9,?_⟩
  intro m n a ha k
  induction k with
  | zero =>
    have hh := Computes.zero (Marks m) (Pins m d)
    simp only [Pins,width_array,width_bool,Fintype.card_fin] at hh
    exact (hh.mono (by ring_nf; omega) (Nat.zero_le _)).change
      (fun x => by funext i l; simp [wires,paths])
  | succ k ih =>
    have hw := (hv.rows (Fin m)).input (split_layout _ _ _).symm
    have hh := ((hu a ha).seq (ih.tensor (Computes.copy (Pins m d)))).seq hw
    simp only [Pins,width_array,width_bool,Fintype.card_fin] at hh
    refine (hh.mono (by ring_nf; omega) (by ring_nf; omega)).change ?_
    intro x
    funext i l
    exact Bool.or_comm _ _

end HexagonV2.Transport
