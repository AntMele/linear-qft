import UnitaryQFT.Product.ModularTree

/-! End-to-end reversible cost of the address in the recursive trial.
The input chunks need only be readable by projections. A fixed cyclic
rotation of any chunk is also implemented entirely by wiring. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts
open scoped Classical
variable {M p s r g h b n m l a j k B : ℕ} [NeZero M] {C K I J : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype C] [DecidableEq C]

def bundle (e : W p I × W p I ≃ Word B) (x y : Grid M I) :=
  e (enc p x,enc p y)

theorem bundle_wiring (p : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ e : W p I × W p I ≃ Word (2*p*Fintype.card I), Wiring e := by
  rw [show 2*p*Fintype.card I = width (W p I × W p I) by simp [W];ring]
  obtain ⟨e,he,_⟩ := word_wiring (W p I × W p I)
  exact ⟨e.symm,he.symm⟩

def Wired {X : Type} [Reg X] (p : ℕ) (x : X → Grid M K) :=
  ∃ f : X → W p K, Projection f ∧ ∀ z, dec M (f z) = x z

omit [NeZero M] in
theorem Wired.of_words {X : Type} [Reg X] {f : X → W p K} (hf : Projection f) :
    Wired p (fun z => dec M (f z)) := ⟨f,hf,fun _ => rfl⟩

omit [NeZero M] in
theorem Wired.chunk {X : Type} [Reg X] {f : X → W p K} (hf : Projection f)
    (hp : M+1 = 2^p) (s : K → ℕ) (n : ℕ) :
    Wired p (M:=M) (fun z i => ↑(Product.rotate n p (s i) (f z i).val)) := by
  have he (i : K) : ∃ t : Word p → Word p, Projection t ∧
      ∀ x, decode M (t x) = ↑(Product.rotate n p (s i) x.val) := by
    by_cases h : s i < n ∧ n ≤ p+s i
    · obtain ⟨t,ht,ht'⟩ := shifted (p+s i-n) (by omega) hp
      exact ⟨t,ht,fun x => by rw [ht']; simp [Product.rotate,h,decode]⟩
    · exact ⟨fun _ => 0,Projection.const _,fun x => by simp [Product.rotate,h,decode]⟩
  choose t ht ht' using he
  refine ⟨fun x i => t i (f x i),?_,fun _ => funext (fun _ => ht' _ _)⟩
  rintro ⟨i,u⟩
  exact ((ht i).comp ((at_proj i).comp hf)) u

theorem Fast.address (hp : M+1 = 2^p) {F : Check M I K J}
    (hF : Fast p F g) {x y : Shift s → Grid M K} (hx : Wired p x) (hy : Wired p y)
    {e : Word r ≃ W p J} (he : Wiring e) {w : W p I × W p I ≃ Word B} (hw : Wiring w) :
    Computes (Product.address (residues M e)
      (substituted F.Aᵀ F.Bᵀ (fun z => F.Uᵀ *ᵥ x z) (fun z => F.Vᵀ *ᵥ y z) (bundle w)))
      (g+g+Fintype.card J*(56*p+56)+(51*B+5)) := by
  obtain ⟨f,hf,hf'⟩ := hx
  obtain ⟨d,hd,hd'⟩ := hy
  have hl := Computes.pre hF.1 (projPair (hf.comp Projection.fst) Projection.snd)
  have hr := Computes.pre hF.2 (projPair (hd.comp Projection.fst) Projection.snd)
  have hh : Projection w := fun i => .inr (hw i)
  apply address_cost hp he
  have hc := (hl.pair hr).map hh
  simp only [hf',hd'] at hc
  exact hc

def factor (b c : ℕ) := 2*level 1 b c + 744

/-- Linear gate and temporary qubit bound for all recursive depths.
Both the seed unpacking and the final address packing use permutations
of wires. These are also suitable for conjugating the core circuit. -/
theorem flat_address [NeZero p] (hp : M+1 = 2^p) (a j : ℕ)
    (G : ∀ i : ℕ, Net p b (Fin i) C)
    {x y : Shift s → Grid M (Fin (span a j) × C)} (hx : Wired p x) (hy : Wired p y) :
    let l := span a j
    let B := 2*p*positions l C
    let F := (tree M a G j).renumber (enumeration _ _) (numbering _ _)
    ∃ (e : Word (p*columns l C) ≃ W p (Fin (columns l C)))
      (w : W p (Fin (positions l C)) × W p (Fin (positions l C)) ≃ Word B),
      Wiring e ∧ Wiring w ∧
      Computes (Product.address (residues M e)
        (substituted F.Aᵀ F.Bᵀ (fun z => F.Uᵀ *ᵥ x z) (fun z => F.Vᵀ *ᵥ y z) (bundle w)))
          (factor b (Fintype.card C)*(p*l*Fintype.card C) + 5) := by
  obtain ⟨e,he⟩ := (show ∃ e : Word (p*columns (span a j) C) ≃ W p (Fin (columns (span a j) C)),
      Wiring e by
        have h := seed_words p (Fin (columns (span a j) C))
        rw [Fintype.card_fin] at h
        exact h)
  obtain ⟨w,hw⟩ := (show ∃ w : W p (Fin (positions (span a j) C)) ×
      W p (Fin (positions (span a j) C)) ≃ Word (2*p*positions (span a j) C), Wiring w by
        have h := bundle_wiring p (Fin (positions (span a j) C))
        rw [Fintype.card_fin] at h
        exact h)
  refine ⟨e,w,he,hw,((flat_fast hp a j G).address hp hx hy he hw).mono ?_⟩
  have hl := Nat.le_mul_of_pos_left (span a j * Fintype.card C) (NeZero.pos p)
  simp only [Fintype.card_fin,columns,positions,factor]
  ring_nf at hl ⊢
  omega

end UnitaryQFT.Product.Cyclic.Modular
