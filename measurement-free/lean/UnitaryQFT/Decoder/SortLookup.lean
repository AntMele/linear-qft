import UnitaryQFT.Decoder.SortHeaders

/-! Column queries in an array of Appendix F. There is one request per
row and a header per column. Both the requests and the contents of
the headers can vary. Many rows can request the same column. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding

variable {q : ℕ} {I A : Type} [Fintype I] [DecidableEq I] [Reg A]

abbrev Query (I A : Type) (q : ℕ) := (I → Word q) × (Word q → A)

def packet (x : Query I A q) : Word q ⊕ I → Record q A
  | .inl a => (a,false,x.2 a)
  | .inr i => (x.1 i,true,zeros A)

theorem packet_proj {J : Type} [Fintype J] [DecidableEq J] (e : J → Word q ⊕ I) :
    Projection (fun x : Query I A q => packet x ∘ e) := by
  rintro ⟨i,j⟩
  have hp : Projection (fun x : Query I A q => packet x (e i)) := by
    cases e i with
    | inl a => exact projPair (Projection.const a) (projPair (Projection.const false)
        ((get_proj a).comp Projection.snd))
    | inr k =>
      exact projPair ((get_proj k).comp Projection.fst) (Projection.const (true,zeros A))
  exact hp j

omit [Fintype I] [DecidableEq I] in
theorem packet_valid {n : ℕ} (e : Fin n ≃ (Word q ⊕ I)) (x : Query I A q) :
    Valid (packet x ∘ e) x.2 := by
  constructor
  · intro a
    refine ⟨e.symm (.inl a),?_⟩
    simp [packet]
  · intro i
    cases h : e i <;> simp [h,packet]

theorem lookup_raw (A : Type) [Reg A] (hi : Fintype.card I = 2^q) :
    Computes (fun x : Query I A q => x.2 ∘ x.1)
      (2^(q+1)*(q+1+1)^2 * price (q+1) (Record q A) A + 2^(q+1)*(width A*180)) := by
  let J := Fin (2^(q+1))
  let e : J ≃ (Word q ⊕ I) := Fintype.equivOfCardEq (by
    simp only [J,Fintype.card_fin,Fintype.card_sum,card_word,hi,pow_succ,mul_two])
  obtain ⟨C,_,hs,_,hc⟩ := routed_network (B:=A) (q+1) (tag_proj (A:=A) (q:=q))
  obtain ⟨F,hF,h⟩ := headers A q (2^(q+1))
  have hr : Projection (fun y : J → A => fun i : I => y (e.symm (.inr i))) :=
    fun p => .inr ⟨(e.symm (.inr p.1),p.2),fun _ => rfl⟩
  convert ((hc F hF).pre (packet_proj e)).map hr using 1
  funext x i
  let y := packet x ∘ e
  let π := perm C (keys tag y)
  have hv : Valid (sorted C tag y) x.2 := packet_valid (π.trans e) x
  change x.2 (x.1 i) = F (sorted C tag y) (π.symm (e.symm (.inr i)))
  rw [h _ _ (hs y) hv]
  change x.2 (x.1 i) = x.2 (packet x (e (π (π.symm (e.symm (.inr i)))))).1
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

/-- The scan is linear in the total payload size. Sorting and returning
the answers costs O(R (q+1)^2) switches on R = 2^q rows. -/
theorem lookup_cost (A : Type) [Reg A] (hi : Fintype.card I = 2^q) :
    Computes (fun x : Query I A q => x.2 ∘ x.1)
      (10000 * 2^q * (q+1)^2 * (q+1+width A)) := by
  apply (lookup_raw A hi).mono
  simp only [price,Record,width_prod,width_word,width_bool,pow_succ _ q]
  generalize 2^q = n
  generalize width A = m
  ring_nf
  gcongr <;> omega

end UnitaryQFT.Voting.Sort
