import UnitaryQFT.Printer.PreparedBank

/-! The edge list determines two plans. The forward plan adds along the edges and the transpose reverses them. We can bound either direction on its own or both at once. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}

structure Flows (S : Frame) (dir : Option Bool) (s g : S → ℕ)
    {I J : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] (c : ∀ i, Net (I i) (J i)) : Prop where
  go : dir ≠ some false → Plans S (fun i => g i * Net.fee (s i)) (fun i => (c i).go (s i))
  back : dir ≠ some true → Plans S (fun i => g i * Net.fee (s i)) (fun i => (c i).back (s i))

namespace Flows

theorem mono (y : Flows S dir s g c) (h : ∀ i, g i ≤ b i) : Flows S dir s b c :=
  ⟨fun t => (y.go t).mono (fun i => Nat.mul_le_mul_right _ (h i)),
   fun t => (y.back t).mono (fun i => Nat.mul_le_mul_right _ (h i))⟩

theorem pull (y : Flows S dir s g c) (l : Along T S r) :
    Flows T dir (s ∘ r) (g ∘ r) (fun i => c (r i)) :=
  ⟨fun t => (y.go t).pull l,fun t => (y.back t).pull l⟩

theorem link (a : Flows S dir s g c) (b : Flows S dir s h t) (e : Indexing S v)
    (fs : FastNat S s) : Flows S dir s (fun i => g i+h i+(v i).count)
      (fun i => (c i).link (v i) (t i)) := by
  constructor
  · intro j
    apply ((a.go j).chain (b.go j) (e.bits fs) (e.count.mul fs)).mono
    intro i
    simp only [Net.fee]
    ring_nf
    omega
  · intro j
    apply ((b.back j).chain (a.back j) (e.bits fs) (e.count.mul fs)).mono
    intro i
    simp only [Net.fee]
    ring_nf
    omega

omit [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] in
theorem edges {l : ∀ i, K i → I i} {w : ∀ i, K i → J i} (fs : FastNat S s)
    (e : Indexing S z) (a : Map S l) (b : Map S w) :
    Flows S dir s (fun i => (z i).count) (fun i => Net.edges (z i) (l i) (w i)) := by
  constructor
  · intro _
    unfold Net.edges Net.edgePlan
    apply Plans.distribute fs e b
    exact fun h _ hj => ⟨fun k _ hk => (((a.on h hj).pull k).pair hk).inr _⟩
  · intro _
    unfold Net.edges Net.edgePlan
    apply Plans.distribute fs e a
    exact fun h _ hj => ⟨fun k _ hk => (((b.on h hj).pull k).pair hk).inr _⟩

theorem inject {w : ∀ i, I i ↪ J i} (fs : FastNat S s) (e : Indexing S u)
    (a : Map S (fun i => (w i).toFun)) :
    Flows S dir s (fun i => (u i).count) (fun i => Net.inject (u i) (w i)) :=
  edges fs e (Map.refl _ _) a

theorem same (fs : FastNat S s) (e : Indexing S u) :
    Flows S dir s (fun i => (u i).count) (fun i => Net.same (u i)) :=
  edges fs e (Map.refl _ _) (Map.refl _ _)

end Flows

end UnitaryQFT.Preprocessing.Wired.Printer
