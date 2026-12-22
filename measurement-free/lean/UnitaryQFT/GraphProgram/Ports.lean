import UnitaryQFT.GraphProgram.Minimum

/-! Test the binary port table against explicitly listed vectors in both directions. Each individual probe contains only finite sums and comparisons of residues and integers. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Finset
variable {M b r : ℕ} [NeZero M]

def probes (M b r : ℕ) [NeZero M] : List (Probe M b r) :=
  let sending := (List.finRange 5).product (fields M r)
  let receiving := choices (values M) (fun _ => 0) (locations b)
  sending.map Sum.inl ++ receiving.map Sum.inr

theorem probes_all (q : Probe M b r) : q ∈ probes M b r := by
  cases q with
  | inl pair =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨pair,
      List.mem_product.mpr ⟨List.mem_finRange _,choices_all _ _ _ values_all List.mem_finRange _⟩,
      rfl⟩))
  | inr t =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨t,
      choices_all _ _ _ values_all locations_all _,rfl⟩))

@[simp] theorem probes_size (b r : ℕ) :
    (probes M b r).length = 5*M^r+M^D b := by simp [probes,fields]

def inspect {I C : Type} [Fintype C]
    (H K L : ℕ) (S : Finset I) (A : I → C → Bool) (x : C → ZMod M) : Bool :=
  decide (Port.thin x ≤ L → (∃ i, 2*M < K*mag (x i)) →
    S.card ≤ 4*(S.filter fun i => M < H*mag (Port.project x (A i))).card)

def probe (T : ℕ) (A : Table b r) : Probe M b r → Bool
  | .inl (i,x) => inspect 128 96 r (Port.group b i) A x
  | .inr y => inspect 8192 1024 T univ (Port.trans _ _ A) y

theorem probe_eq (T : ℕ) (A : Table b r) :
    ((probes M b r).all (probe T A)) = checkTable M T A := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,checkTable_iff,valid,Fintype.card_fin]
  constructor
  · intro h
    constructor
    · intro i x
      simpa only [probe,inspect,decide_eq_true_eq] using h (.inl (i,x)) (probes_all _)
    · intro y
      simpa only [probe,inspect,decide_eq_true_eq] using h (.inr y) (probes_all _)
  · rintro ⟨h₁,h₂⟩ (⟨⟨i,x⟩⟩|⟨y⟩) _
    · simpa only [probe,inspect,decide_eq_true_eq] using h₁ i x
    · simpa only [probe,inspect,decide_eq_true_eq] using h₂ y

def select (M b r T : ℕ) [NeZero M] : Table b r :=
  let ps := probes M b r
  pick tableKey tableKey_injective (tables b r) (fun A => ps.all (probe T A)) (fun _ _ => false)

theorem select_eq (k : ℕ) : select M (2^k) ((2*k)^10) ((2*k)^6) = table M k := by
  simp only [select,probe_eq,table]
  exact pick_eq _ _ _ _ _ tables_all

end UnitaryQFT.Preprocessing.Graph.Program
