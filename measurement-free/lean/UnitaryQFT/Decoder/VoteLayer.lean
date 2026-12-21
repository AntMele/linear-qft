import UnitaryQFT.Decoder.Locate

/-! Voting at one scale. Grouping by buckets is a fixed permutation,
so each bucket runs the parity and locator circuit only once. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT LinearQFT.Circuit Finset Encoding Subword
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] (P : Partitions I) {u : ℕ} (c : Color)

abbrev Layers (u : ℕ) (c : Color) := ↥(univ.image (P.bucket u c))

def groupOf (u : ℕ) (c : Color) (i : I) : P.Layers u c :=
  ⟨P.bucket u c i,mem_image_of_mem _ (mem_univ i)⟩

theorem layer_count (h : ∀ i, (P.bucket u c i).card = 2^(8*u)) :
    Fintype.card (P.Layers u c) * 2^(8*u) = Fintype.card I := by
  let S := univ.image (P.bucket u c)
  have hh : S.biUnion id = univ := by
    apply eq_univ_of_forall
    intro i
    exact mem_biUnion.mpr ⟨P.bucket u c i,mem_image_of_mem _ (mem_univ i),P.mem _ _ _⟩
  have hd : Set.PairwiseDisjoint (↑S : Set (Finset I)) id := by
    intro A hA B hB hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨y,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun i hi hj =>
      hn ((P.same _ _ x i hi).symm.trans (P.same _ _ y i hj))
  calc
    _ = ∑ _ ∈ S, 2^(8*u) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe]
    _ = ∑ B ∈ S, (id B).card := by
      refine sum_congr rfl fun B hB => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      exact (h i).symm
    _ = _ := by rw [← card_biUnion hd,hh,card_univ]

def address (h : ∀ i, (P.bucket u c i).card = 2^(8*u)) (r : P.Layers u c) :
    ↥r.val ≃ Locate.Addr (8*u) := by
  refine Equiv.ofBijective (fun z => P.addr u c z.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    obtain ⟨k,_,hr⟩ := mem_image.mp r.property
    apply Subtype.ext
    apply P.unique u c i j _ e
    rw [P.same u c k i (hr.symm ▸ hi),hr]
    exact hj
  · obtain ⟨i,_,hr⟩ := mem_image.mp r.property
    rw [Fintype.card_coe,← hr,h]
    simp [Locate.Addr,ZMod.card]

def proposed (u : ℕ) (x : I → Bool) (c : Color) (i : I) :=
  decide (P.checks (support x) u c i = (1,P.addr u c i))

theorem proposed_cost (h : ∀ i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun x => P.proposed u x c) (122*Fintype.card I) := by
  let a := P.address c h
  let read (x : I → Bool) (r : P.Layers u c) : Locate.Table (8*u) :=
    fun z => x ((a r).symm z).1
  let out (x : I → Bool) (r : P.Layers u c) (z : Locate.Addr (8*u)) :=
    decide (Locate.fold (read x r) = (1,z))
  have hr (r : P.Layers u c) : Projection (fun x => read x r) :=
    fun p => .inr ⟨(((a r).symm p.1).1,p.2),fun _ => rfl⟩
  have hp : Projection (fun w : P.Layers u c → Locate.Table (8*u) =>
      fun i => w (P.groupOf u c i) (P.addr u c i)) :=
    fun p => .inr ⟨(P.groupOf u c p.1,P.addr u c p.1,p.2),fun _ => rfl⟩
  have hc := (Computes.assemble (f:=out) (fun r => (Locate.bucket _).pre (hr r))).map hp
  rw [← Nat.mul_assoc,Nat.mul_comm _ 122,Nat.mul_assoc,P.layer_count c h] at hc
  convert hc using 1
  funext x i
  have he : Locate.fold (read x (P.groupOf u c i)) = P.checks (support x) u c i := by
    unfold Locate.fold checks
    rw [← Finset.sum_coe_sort (P.bucket u c i) _]
    symm
    apply Fintype.sum_equiv (a (P.groupOf u c i))
    intro j
    simp only [read,Equiv.symm_apply_apply,support,mem_filter,mem_univ,true_and]
    rfl
  simp only [out,he,proposed]


private theorem support_add (x y : I → Bool) :
    support (fun i => x i ^^ y i) = support x ∆ support y := by
  ext i
  simp only [support,mem_symmDiff,mem_filter,mem_univ,true_and]
  cases x i <;> cases y i <;> decide

def update (u : ℕ) (s : Color → I → Bool) (x : I → Bool) (i : I) :=
  x i ^^ decide (5 ≤ (univ.filter (fun c =>
    P.proposed u (fun j => s c j ^^ x j) c i = true)).card)

theorem update_cost (h : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun z : (Color → I → Bool) × (I → Bool) => P.update u z.1 z.2)
      (10000*Fintype.card I) := by
  let X := (Color → I → Bool) × (I → Bool)
  let received (z : X) (c : Color) (i : I) := z.1 c i ^^ z.2 i
  let proposals (z : X) (c : Color) := P.proposed u (received z c) c
  have hc (c : Color) : Computes (fun z => proposals z c) (Fintype.card I * 5 + 122 * Fintype.card I) := by
    refine Computes.seq (f:=fun z => received z c) ?_ (P.proposed_cost c (h c))
    apply Computes.assemble
    intro i
    have hl : Projection (fun z : X => z.1 c i) :=
      fun j => .inr ⟨Sum.inl (c,i,j),fun _ => rfl⟩
    have hr : Projection (fun z : X => z.2 i) :=
      fun j => .inr ⟨Sum.inr (i,j),fun _ => rfl⟩
    exact Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)
  have hc' := Computes.assemble (f:=proposals) hc
  let majority (z : X) (i : I) :=
    z.2 i ^^ decide (5 ≤ (univ.filter (fun c => z.1 c i = true)).card)
  have hm : Computes majority (Fintype.card I * 8500) := by
    apply Computes.assemble
    intro i
    have hp : Projection (fun z : X => fun c => z.1 c i) :=
      fun j => .inr ⟨Sum.inl (j.1,i,j.2),fun _ => rfl⟩
    have hr : Projection (fun z : X => z.2 i) :=
      fun j => .inr ⟨Sum.inr (i,j),fun _ => rfl⟩
    have hx := Sparse.bit_xor (Computes.proj hr)
      (Computes.atMost hp 4 (d:=4) (by decide)).negate
    convert hx.mono (by decide : _ ≤ 8500) using 1
    funext z
    simp [majority,← decide_not]
    omega
  apply ((hc'.pair (Computes.proj Projection.snd)).seq hm).mono
  simp only [Color,Fintype.card_fin]
  omega

theorem update_eq {s : Color → I → Bool} {X : Finset I}
    (hs : ∀ c i, P.checks (support (s c)) u c i = P.checks X u c i) (E : Finset I) :
    support (P.update u s (indicator (X ∆ E))) =
      X ∆ (E ∆ univ.filter (fun i => 5 ≤ (P.votes u E i).card)) := by
  have hx (x y : Check u) : x + (x+y) = y := by
    rw [← add_assoc,show x+x = 0 by
      exact Prod.ext (CharTwo.add_self_eq_zero x.1)
        (funext fun j => CharTwo.add_self_eq_zero (x.2 j)),zero_add]
  unfold update
  rw [support_add,support_indicator,← symmDiff_assoc]
  simp only [proposed,support_add,support_indicator,checks_xor,hs,hx,
    decide_eq_true_eq,checks_report]
  ext i
  simp [support,votes,mem_symmDiff]

end UnitaryQFT.Voting.Partitions
