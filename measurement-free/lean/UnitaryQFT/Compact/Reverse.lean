import UnitaryQFT.Compact.Forward

/-! For each marked input the return circuit retrieves its own answer. The register of answers has the final width throughout the descent. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


open Code

theorem return_charge (h : n ≤ m) (t : i ≤ m) :
    m*d+n*w+(7*m+m*price d b*(k+1)+
      (n+i*w+((m*d+(7*m+m*price d b*(k+1))+
      (6*(m*d+m)+m*d+m+m*d*4701+n*1+6*n))+6*(i*w))))+
      m*d*(4700*w+1) ≤ m*rate d b*(k+w+1) := by
  have hw := Nat.mul_le_mul_right w h
  have tw := Nat.mul_le_mul_right w t
  unfold rate moving
  ring_nf at hw tw ⊢
  omega

@[inline] def reverseStep (a : Ports m n d) (b : ℕ) (h : Valid a b R) (k w : ℕ)
    (t : i ≤ m) {f : Marks n × Words i w → Words n w} {cost : ℕ}
    (c : Code f cost) : Code (fun x : Marks m × Words i w =>
      back a (paths a k x.1) (f (busy a (paths a k x.1),x.2)))
      (m*rate d b*(k+w+1)+cost) := by
  let e := edgeOrder m d
  let p := (routing a b h k).pre (r:=fun j => Sum.inr (Sum.inl j)) (u:=@Prod.fst (Marks m) (Words i w)) (fun _ _ => rfl) (lineOrder m)
  let u := p.thenDo (flags e) (used a)
  let v := u.both (read (r:=fun j => Sum.inr (Sum.inr j)) (f:=@Prod.snd (Marks m) (Words i w)) (fun _ _ => rfl) ((Index.fin i).bits w))
  let s := v.thenDo (joinOrder (lineOrder n) ((Index.fin i).bits w)) c
  refine ((p.both s).thenDo (joinOrder (flags e) ((Index.fin n).bits w))
    (transmitCode w e (dest a) Prod.fst)).weaken ?_
  have hc := return_charge (b:=b) (d:=d) (k:=k) (w:=w) h.fewer t
  simp only [edgeOrder,e,Index.fin,Index.prod]
  omega

namespace Network

def replyCode (r : Network) (w u v : ℕ) :
    Code (reply (b:=w) r u v) (2*r.charge (u+v) w) := by
  induction v with
  | zero =>
    have h := r.base_charge u w
    exact (read (r:=fun j => Sum.inr (Sum.inr j)) (f:=@Prod.snd (Marks (r.slotsAt u)) (Words (r.slotsAt u) w)) (fun _ _ => rfl)
      ((Index.fin (r.slotsAt u)).bits w)).weaken (by
        change 6*(r.slotsAt u*w) ≤ 2*r.charge u w;omega)
  | succ v ih =>
    let t := reverseStep (r.ports (u+v)) r.bits (r.valid _) (r.steps (u+v)) w
      (r.slots_mono (by omega : u ≤ u+v+1)) ih
    refine (t.same (v:=reply r u (v+1)) (by intro x;rfl)).weaken ?_
    have h := r.tail_charge (u+v) w
    have hu : r.slotsAt (u+v+1)*rate 1024 r.bits*(r.steps (u+v)+w+1) ≤
        r.charge (u+v+1) w := by
      unfold charge
      apply Nat.mul_le_mul_left
      unfold steps;omega
    rw [← Nat.add_assoc u v 1]
    omega

end Network

end Compact

end UnitaryQFT.Preprocessing.Wired
