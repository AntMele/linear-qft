import UnitaryQFT.Printer.SplitNet

/-! The space bound for a cached level needs only the numbers of edges. It holds for any choice of ports, even if some edges coincide. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


open Encoder

structure NetworkSize {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (c : Net I J) (a : ℕ) : Prop where
  go : ∀ s, (c.go s).Cost (a*Net.fee s)
  back : ∀ s, (c.back s).Cost (a*Net.fee s)

namespace NetworkSize

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {c : Net I J} {t : Net J K} {x : Net I K} {a b : ℕ}

theorem mono (hc : NetworkSize c a) (h : a ≤ b) : NetworkSize c b :=
  ⟨fun s => (hc.go s).mono (Nat.mul_le_mul_right _ h),
   fun s => (hc.back s).mono (Nat.mul_le_mul_right _ h)⟩

theorem link (hc : NetworkSize c a) (ht : NetworkSize t b) (e : Index J) :
    NetworkSize (c.link e t) (a+b+e.count) := by
  constructor
  · intro s
    apply ((hc.go s).chain (ht.go s) (e.bits s)).mono
    unfold Net.fee
    ring_nf
    omega
  · intro s
    apply ((ht.back s).chain (hc.back s) (e.bits s)).mono
    unfold Net.fee
    ring_nf
    omega

theorem split (hc : NetworkSize c a) (ht : NetworkSize x b)
    (e : Index I) (v : Index J) (w : Index K) :
    NetworkSize (c.split e v w x) (a+b+3*e.count+v.count+w.count) := by
  constructor
  · intro s
    apply (((hc.go s).pair (ht.go s)).chain (Net.glue_cost s v w)
      (joinOrder (v.bits s) (w.bits s))).mono
    unfold Net.fee
    ring_nf
    omega
  · intro s
    apply ((((Net.part_cost s v (Sum.inl : J → J ⊕ K)).chain (hc.back s) (v.bits s)).pair
      ((Net.part_cost s w (Sum.inr : K → J ⊕ K)).chain (ht.back s) (w.bits s))).chain
        (plus_cost s e) (joinOrder (e.bits s) (e.bits s))).mono
    unfold Net.fee
    ring_nf
    omega

theorem inject (e : Index I) (w : I ↪ J) : NetworkSize (Net.inject e w) e.count :=
  ⟨(Net.inject_prints e w).first,(Net.inject_prints e w).second⟩

theorem same (e : Index I) : NetworkSize (Net.same e) e.count :=
  ⟨(Net.same_prints e).first,(Net.same_prints e).second⟩

theorem compressor (R : Reader) (p : ℕ) :
    NetworkSize (compressorNet R p) (1024*Encoder.width R (p+1)) := by
  rw [Nat.mul_comm]
  unfold compressorNet edgeNet Net.edges Net.edgePlan
  exact ⟨fun _ => distribute_cost ..,fun _ => distribute_cost ..⟩

theorem levels (R : Reader) (p : ℕ) : NetworkSize (tower R p) (4096*Encoder.width R p) := by
  induction p with
  | zero =>
    rw [tower]
    exact (same (Index.fin _)).mono (Nat.le_mul_of_pos_left _ (by decide : 0 < 4096))
  | succ p ih =>
    let v := Index.fin (Encoder.width R (p+1))
    let w := Index.fin (Encoder.width R p)
    let u := Index.fin (extent R p)
    let e := level v.count u.count w.count
    have hc := compressor R p
    have last := (inject u (Encoder.embed (room R p))).link hc v
    have post := (same u).split last u u w
    have sub := (hc.link ih w).link post u
    have full := (same v).split sub v v (u.sum w)
    rw [tower]
    apply (full.link (inject e e.name.symm.toEmbedding) e).mono
    have := width_step R p
    have := extent_le R p
    simp only [e,v,u,w,level,Index.sum,Index.fin]
    omega

end NetworkSize

end UnitaryQFT.Preprocessing.Wired.Printer
