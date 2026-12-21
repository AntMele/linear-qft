import UnitaryQFT.Decoder.GridGather
import UnitaryQFT.Decoder.VoteSyndrome

/-! Voting on the compact records of Appendix F. We run a two-color
comparison for each pair of distinct colors. The nine answers at each
source bucket determine both the majority and the first proposer. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {P : Partitions I} {c d : Color}

abbrev Place (P : Partitions I) (u : ℕ) := Σ c : Color, P.Layers u c
abbrev Banks (P : Partitions I) (u : ℕ) := Place P u → Rec u

def get (P : Partitions I) (u : ℕ) (c : Color) (z : Banks P u) : Bank P u c :=
  fun j => z ⟨c,j⟩

theorem get_proj (P : Partitions I) (u : ℕ) (c : Color) : Projection (get P u c) :=
  fun p => .inr ⟨(⟨c,p.1⟩,p.2),fun _ => rfl⟩

def samePlace (P : Partitions I) (u : ℕ) (c d : Color)
    (z : Banks P u) (j : P.Layers u c) : Bool :=
  if c = d then (z ⟨c,j⟩).1
  else agreement P u c d (get P u c z,get P u d z) j

def rows (I : Type) [Fintype I] (u : ℕ) := Fintype.card I / 2^(bits u)
def price (I : Type) [Fintype I] (u : ℕ) := rows I u * (1+8*u)^3

theorem rowCount {h : c ≠ d} (G : Layout P u h) :
    Fintype.card G.Row = rows I u := by
  unfold rows bits
  rw [← G.headers,Nat.mul_div_cancel _ (by positivity)]

theorem samePlace_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (c d : Color) : Computes (samePlace P u c d) (32000 * price I u) := by
  by_cases h : c = d
  · have hp : Projection (samePlace P u c d) := by
      rintro ⟨j,b⟩
      exact .inr ⟨(⟨c,j⟩,Sum.inl b),fun z => by simp [samePlace,h]⟩
    exact (Computes.proj hp).mono (by omega)
  obtain ⟨G⟩ := hg c d h
  have hh := G.agreement_cost.pre (projPair (get_proj P u c) (get_proj P u d))
  rw [rowCount,mul_left_comm] at hh
  convert hh using 1
  funext z p
  rw [samePlace,if_neg h]

def home (P : Partitions I) (u : ℕ) (c : Color) (i : I) : Place P u :=
  ⟨c,P.groupOf u c i⟩

def names (z : Banks P u) (c : Color) (i : I) :=
  accepts (z (home P u c i)) (P.addr u c i)

theorem names_unique {z : Banks P u} {i j : I} (hi : names z c i)
    (hj : names z c j) (he : P.groupOf u c i = P.groupOf u c j) : i = j := by
  have hh : home P u c i = home P u c j := congrArg (Sigma.mk c) he
  have hv : P.bucket u c i = P.bucket u c j := congrArg Subtype.val he
  apply P.unique u c i j (by rw [hv]; exact P.mem _ _ _)
  have heq : packed (P.addr u c i) = packed (P.addr u c j) := by rw [← hi.2,← hj.2,hh]
  exact funext fun l => Locate.bit_inj (congrFun heq l)

theorem samePlace_eq {z : Banks P u} {i : I} (hi : names z c i) (d : Color) :
    samePlace P u c d z (P.groupOf u c i) = true ↔ names z d i := by
  by_cases h : c = d
  · subst d
    exact iff_of_true (by rw [samePlace,if_pos rfl]; exact hi.1) hi
  rw [samePlace,if_neg h,agreement,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hc,hd⟩
    have := names_unique hi (show names z c j from hc) hj.symm
    subst j
    exact hd
  · exact fun hd => ⟨i,rfl,hi,hd⟩

def extendFlags (P : Partitions I) (u : ℕ) (c : Color) (x : P.Layers u c → Bool)
    (p : Place P u) : Bool :=
  if he : p.1 = c then x (he ▸ p.2) else false

theorem extendFlags_proj (P : Partitions I) (u : ℕ) (c : Color) :
    Projection (extendFlags P u c) := by
  rintro ⟨⟨a,p⟩,b⟩
  by_cases h : a = c
  · subst a
    exact .inr ⟨(p,b),fun _ => by simp [extendFlags]⟩
  exact .inl ⟨false,fun z => by simp [extendFlags,h]⟩

def tally (P : Partitions I) (u : ℕ) (z : Banks P u) (p : Place P u) (d : Color) :=
  samePlace P u p.1 d z p.2

theorem tally_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h)) :
    Computes (tally P u) (2592000 * price I u) := by
  let f (z : Banks P u) (ij : Color × Color) :=
    extendFlags P u ij.1 (samePlace P u ij.1 ij.2 z)
  have hh (ij : Color × Color) : Computes (fun z => f z ij) (32000 * price I u) :=
    (samePlace_cost hg _ _).map (extendFlags_proj P u _)
  have hp : Projection (fun z : Color × Color → Place P u → Bool =>
      fun (p : Place P u) (d : Color) => z (p.1,d) p) :=
    fun p => .inr ⟨((p.1.1,p.2.1),p.1,p.2.2),fun _ => rfl⟩
  have hc := (Computes.assemble (f:=f) hh).map hp
  rw [show Fintype.card (Color × Color) = 81 by simp [Color]] at hc
  convert hc.mono (show _ ≤ 2592000 * price I u by omega) using 1
  funext z p d
  simp [f,extendFlags,tally]

end UnitaryQFT.Voting.Grid
