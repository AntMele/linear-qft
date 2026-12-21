import UnitaryQFT.Classical.GraphSearch

/-! One binary table serves all levels at a fixed modulus. Enumerate
its rows in the same canonical order as the port matchings. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product.Cyclic Finset

abbrev Table (b r : ℕ) := Ports b → Fin r → Bool

variable {b r M p a k z : ℕ} [NeZero M] [NeZero p]

def valid (M T : ℕ) [NeZero M] (A : Table b r) : Prop :=
  (∀ i, Port.good (H:=128) M 96 (Fintype.card (Fin r)) (Port.group b i) A) ∧
    Port.good (H:=8192) M 1024 T univ (Port.trans _ _ A)

def checkTable (M T : ℕ) [NeZero M] (A : Table b r) : Bool :=
  @decide (valid M T A) (by unfold valid Port.good; infer_instance)

theorem checkTable_iff (T : ℕ) (A : Table b r) : checkTable M T A = true ↔ valid M T A :=
  by
    letI : Decidable (valid M T A) := by unfold valid Port.good; infer_instance
    exact decide_eq_true_iff

def tableKey (A : Table b r) := ports (fun e => List.ofFn (A e))

theorem tableKey_injective : Function.Injective (tableKey (b:=b) (r:=r)) := by
  intro X Y h
  exact funext fun e => List.ofFn_injective (congrFun (ports_injective h) e)

def table (M k : ℕ) [NeZero M] : Table (2^k) ((2*k)^10) :=
  first tableKey tableKey_injective (checkTable M ((2*k)^6)) (fun _ _ => false)

theorem table_correct (M : ℕ) [NeZero M] (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k) :
    valid M ((2*k)^6) (table M k) := by
  obtain ⟨A,hA⟩ := Port.exists_table M (by positivity)
    (Port.small hk hb (Fintype.card_fin _))
  apply (checkTable_iff _ _).mp
  exact first_accepted _ _ _ _ ⟨A,(checkTable_iff _ _).mpr hA⟩

def network (M p k : ℕ) [NeZero M] [NeZero p] (n : ℕ) :
    Net p (2^k) (Fin n) (Fin ((2*k)^10)) :=
  Port.assign (graphs p k (Fin ((2*k)^10)) n) (table M k)

private theorem assigned (G : ∀ i, Net p (2^k) (Fin i) (Fin r))
    (h : Port.mixing a (k^2) G) (A : Table (2^k) r)
    (ht : valid M ((2*k)^6) A) [Nonempty (Fin r)] :
    localTests M a (k^2) (fun i => Port.assign (G i) A) := by
  obtain ⟨hs,hd⟩ := ht
  intro i
  let H := G (half a i)
  exact ⟨h i,Port.sends H A hs,Port.detects H A hd,
    Port.sends H.rev A hs,Port.detects H.rev A hd⟩

theorem network_correct (M : ℕ) [NeZero M] (hk : 1048576 ≤ k)
    (hb : k^12 ≤ 2^k) (ha : a = 2^z * (2^k)^2) (hp : p ≤ 2^(2*a)) :
    localTests M a (k^2) (network M p k) := by
  haveI : Nonempty (Fin ((2*k)^10)) := Fintype.card_pos_iff.mp
    (by rw [Fintype.card_fin]; positivity)
  have h := graphs_correct hk ha hp (Fin ((2*k)^10))
  exact assigned _ h _ (table_correct M hk hb)

end UnitaryQFT.Preprocessing.Graph
