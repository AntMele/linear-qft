import LinearQFT.Assembly.Split

/-!
Physical storage. The data occupy a single n-bit register. A check
bank contains 2h pairs. The two banks alternate roles, and the same
2h delivery positions are reset in every round.
-/

namespace LinearQFT.Assembly
open Circuit Factory Resource

def transfer : Span := ⟨.transfer,0⟩
def data : Span := ⟨.data,0⟩

def work (p : ℕ) : Set Wire :=
  (Set.range (one carry) ∪ Set.range (word padding p)) ∪ Set.range (word transfer p)

def payload : Row := fun i =>
  (⟨.payload i false,0⟩,⟨.payload i true,0⟩)

def bank (b : Bool) (r : ℕ) : Row := fun i =>
  (⟨.check b (r+i) false,0⟩,⟨.check b (r+i) true,0⟩)

def bundleRow (h : ℕ) (b : Bool) := batchRow h payload (bank b 0) (bank b h)

def held (p h : ℕ) (b : Bool) := checks (bank b 0) (bank b h) p h

def available (p h : ℕ) (b : Bool) :=
  work p ∪ Set.range (group (bundleRow h (!b)) p (4*h))

def pool (p h : ℕ) := available p h false ∪ Set.range (held p h false)

variable {S : Set Wire} {p m h : ℕ} {b : Bool}

theorem work_arithmetic (hs : work p ⊆ S) : Arithmetic S p :=
  ⟨hs (.inl (.inl ⟨(),rfl⟩)),word_injective _ _,fun _ hi => hs (.inl (.inr hi))⟩

theorem work_tag {u : Wire} (hu : u ∈ work p) :
    u.reg = .carry ∨ u.reg = .padding ∨ u.reg = .transfer := by
  rcases hu with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem payload_good (p m : ℕ) : Good (work p) (group payload p m) := by
  constructor
  · rintro ⟨i,j|j⟩ ⟨k,l|l⟩ he <;>
      change Fin m at i k <;> change Fin p at j l <;>
      simp [group,cell,words,payload,Span.get,Fin.val_inj] at he ⊢ <;> simp_all
  · rintro ⟨i,j|j⟩ he <;>
      simpa [group,cell,words,payload,Span.get] using work_tag he

theorem bank_good (p m : ℕ) (b : Bool) (r : ℕ) : Good (work p) (group (bank b r) p m) := by
  constructor
  · rintro ⟨i,j|j⟩ ⟨k,l|l⟩ he <;>
      change Fin m at i k <;> change Fin p at j l <;>
      simp [group,cell,words,bank,Span.get,Fin.val_inj] at he ⊢ <;> simp_all
  · rintro ⟨i,j|j⟩ he <;>
      simpa [group,cell,words,bank,Span.get] using work_tag he

theorem bank_tag {u : Wire} {r : ℕ} (hu : u ∈ Set.range (group (bank b r) p m)) :
    ∃ i < m, ∃ t, u.reg = .check b (r+i) t := by
  rcases hu with ⟨⟨i,j|j⟩,rfl⟩
  · exact ⟨i,i.isLt,false,rfl⟩
  · exact ⟨i,i.isLt,true,rfl⟩

theorem payload_tag {u : Wire} (hu : u ∈ Set.range (group payload p m)) :
    ∃ i < m, ∃ t, u.reg = .payload i t := by
  rcases hu with ⟨⟨i,j|j⟩,rfl⟩
  · exact ⟨i,i.isLt,false,rfl⟩
  · exact ⟨i,i.isLt,true,rfl⟩

theorem held_tag {u : Wire} (hu : u ∈ Set.range (held p h b)) :
    ∃ i < 2*h, ∃ t, u.reg = .check b i t := by
  rw [held,checks,pair_range] at hu
  rcases hu with h1|h2
  · obtain ⟨i,hi,t,ht⟩ := bank_tag h1
    exact ⟨0+i,by omega,t,ht⟩
  · obtain ⟨i,hi,t,ht⟩ := bank_tag h2
    exact ⟨h+i,by omega,t,ht⟩

theorem held_good (p h : ℕ) (b : Bool) : Good (work p) (held p h b) := by
  apply Good.both (bank_good p h b 0) (bank_good p h b h)
  intro i j he
  obtain ⟨k,hk,t,ht⟩ := bank_tag (p := p) (m := h) (b := b) (r := 0)
    (u := group (bank b 0) p h i) ⟨i,rfl⟩
  obtain ⟨l,hl,v,hv⟩ := bank_tag (p := p) (m := h) (b := b) (r := h)
    (u := group (bank b h) p h j) ⟨j,rfl⟩
  rw [he,hv] at ht
  simp at ht
  omega

theorem bundle_view (p h : ℕ) (b : Bool) :
    View (splitBatch p h) (group (bundleRow h b) p (4*h))
      (pair (group payload p (2*h)) (held p h b)) := batch_view _ _ _ _ _

theorem bundle_good (p h : ℕ) (b : Bool) : Good (work p) (group (bundleRow h b) p (4*h)) := by
  apply Good.view _ (bundle_view p h b).symm
  apply Good.both (payload_good _ _) (held_good _ _ _)
  intro i j he
  obtain ⟨k,_,t,ht⟩ := payload_tag (p := p) (m := 2*h) (u := group payload p (2*h) i) ⟨i,rfl⟩
  obtain ⟨l,_,s,hs⟩ := held_tag (p := p) (h := h) (b := b) (u := held p h b j) ⟨j,rfl⟩
  rw [he,hs] at ht
  cases ht

theorem available_eq (p h : ℕ) (b : Bool) :
    available p h b = work p ∪ Set.range (held p h (!b)) ∪ Set.range (group payload p (2*h)) := by
  rw [available,(bundle_view p h (!b)).same,pair_range]
  ext; simp; tauto

theorem return_eq (p h : ℕ) (b : Bool) :
    available p h b ∪ Set.range (held p h b) = pool p h := by
  rw [pool,available_eq,available_eq]
  cases b <;> simp only [Bool.not_true,Bool.not_false]
  ext; simp; tauto

theorem held_free (p h : ℕ) (b : Bool) : Good (available p h b) (held p h b) := by
  rw [available_eq]
  refine ⟨(held_good _ _ _).1,?_⟩
  intro i hi
  obtain ⟨j,_,t,ht⟩ := held_tag (p := p) (h := h) (b := b) (u := held p h b i) ⟨i,rfl⟩
  rcases hi with (h1|h2)|h3
  · exact (held_good _ _ _).2 i h1
  · obtain ⟨_,_,_,hu⟩ := held_tag h2
    rw [ht] at hu
    simp at hu
  · obtain ⟨_,_,_,hu⟩ := payload_tag h3
    rw [ht] at hu
    cases hu

theorem data_free (p h n : ℕ) : Good (pool p h) (word data n) := by
  rw [pool,available_eq]
  refine ⟨word_injective _ _,?_⟩
  intro i hi
  rcases hi with ((h1|h2)|h3)|h4
  · simpa [data,Span.get] using work_tag h1
  · obtain ⟨_,_,_,he⟩ := held_tag h2; cases he
  · obtain ⟨_,_,_,he⟩ := payload_tag h3; cases he
  · obtain ⟨_,_,_,he⟩ := held_tag h4; cases he

end LinearQFT.Assembly
