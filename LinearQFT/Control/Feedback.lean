import LinearQFT.Control.Drives

/-! Classical feedback and the call to the two-stream decoder. -/

namespace LinearQFT.Control
open Assembly DecodeRAM Factory

variable {X : Type} {s : Scope X} {r : X → Sensor} {g a b p h : X → ℕ} {t : X → Traces}

abbrev Replies (r : X → Sensor) := Σ x, (r x).Reply

def received (s : Scope X) (r : X → Sensor) : Scope (Replies r) :=
  fun i => (s i.1).push ((r i.1).save i.2)

theorem received_ext (s : Scope X) (r : X → Sensor) : ScopeExt s (received s r) Sigma.fst :=
  fun hv => (Known.pull hv (fun j : Replies r => j.1)).push (fun j => (r j.1).save j.2)

theorem Known.bound (s : Scope X) (v : X → ℕ) :
    Known (fun x => (s x).bind (v x)) v :=
  ⟨.load 0 (.lit 0),fun _ => rfl⟩

namespace Drives

theorem product (ha : Known s a) (hb : Known s b)
    (ht : Drives (fun i => (s i).bind (a i*b i)) t g) :
    Drives s t (fun i => g i + bits (a i)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨k,c,hc⟩ := ht
  refine ⟨.product u v k,c+u.weight+v.weight+8,?_⟩
  intro i
  simp only [Script.paths,Script.steps,State.product,shiftAdd_final,hu,hv,add_mul]
  exact ⟨(hc i).1,by nlinarith [(hc i).2]⟩

theorem sense {L : ∀ i, (r i).Reply → Traces} (hr : Queries s r)
    (ht : Drives (received s r) (fun j => L j.1 j.2) (fun j => g j.1)) :
    Drives s (fun i => respond (r i) (L i)) (fun i => g i + (r i).work) := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨k,c,hc⟩ := ht
  refine ⟨.sense q k,c+64*(q.weight+1),?_⟩
  intro i
  rw [Script.paths,Script.steps,hq]
  dsimp only
  constructor
  · apply congrArg (respond (r i))
    funext j
    exact (hc ⟨i,j⟩).1
  · have hh : Finset.univ.sup
        (fun z : (r i).Reply => k.steps ((s i).push ((r i).save z))) ≤ c*(g i+1) :=
      Finset.sup_le (fun z _ => (hc ⟨i,z⟩).2)
    rw [add_mul]
    exact Nat.add_le_add (hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) _))

theorem input (hr : Queries s r) :
    Drives s (fun i => traceOf (r i).tape) (fun i => (r i).work) := by
  have hh := sense (g := fun _ => 0) (L := fun _ _ => fixed []) hr (nil _)
  simp only [zero_add] at hh
  apply hh.change
  intro i
  ext t
  simp [respond,fixed,traceOf]

theorem decode (hp : Known s p) (hh : Known s h) (d D : ℕ)
    (hw : ∀ i, p i ≤ (s i).width) (h1 : ∀ i, 0 < p i) (h2 : ∀ i, 0 < h i)
    (hr : ∀ i, h i ≤ (s i).width)
    (ht : Drives (fun i => (s i).decoded (p i) (h i) d D) t g) :
    Drives s t (fun i => g i + h i*(p i+1)) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hh
  obtain ⟨k,c,hc⟩ := ht
  refine ⟨.decode u v d D k,c+localFactor d D+64+u.weight+v.weight+1,?_⟩
  intro i
  simp only [Script.paths,Script.steps,hu,hv,min_eq_left (hw i),min_eq_left (hr i)]
  refine ⟨(hc i).1,?_⟩
  let n := g i + h i*(p i+1)
  have he : h i * p i ≤ n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_left _ _)
  have ht := (decoder_local (d := d) (D := D) (h2 i) (h1 i)).trans
    (Nat.mul_le_mul_left _ (he.trans (Nat.le_succ _)))
  have hb : k.steps ((s i).decoded (p i) (h i) d D) ≤ c*(n+1) :=
    (hc i).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) _))
  have hg : h i*(p i+1) ≤ n := Nat.le_add_left _ _
  rw [decoderSteps]
  change _ ≤ _ * (n+1)
  simp only [add_mul,one_mul]
  have hu' := Nat.le_mul_of_pos_right u.weight (Nat.succ_pos n)
  have hv' := Nat.le_mul_of_pos_right v.weight (Nat.succ_pos n)
  simp only [Nat.succ_eq_add_one] at ht hu' hv'
  omega

end Drives
end LinearQFT.Control
