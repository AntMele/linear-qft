import UnitaryQFT.Encoding.Summands

/-! Exact signed multiplicities. An expansion uses a finite list of unit
contributions. Keeping the signs separately permits a single coherent
application of the same matrix on all labels. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y : Type} {F : Y → X → ℂ} {f g : X → ℂ} {m n : ℕ}

def sign (b : Bool) : ℂ := if b then -1 else 1

def Tickets (F : Y → X → ℂ) (m : ℕ) (f : X → ℂ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (p : T → Bool × Y),
    Fintype.card T ≤ m ∧ ∀ x, ∑ i, sign (p i).1 * F (p i).2 x = f x

theorem Tickets.zero (F : Y → X → ℂ) : Tickets F 0 (fun _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,by simp,fun _ => by simp⟩

theorem Tickets.mono (h : Tickets F m f) (hn : m ≤ n) : Tickets F n f := by
  obtain ⟨T,ft,p,hc,hp⟩ := h
  exact ⟨T,ft,p,hc.trans hn,hp⟩

theorem Tickets.mulInt (h : Tickets F m f) (a : ℤ) :
    Tickets F (a.natAbs*m) (fun x => a * f x) := by
  obtain ⟨T,ft,p,hc,hp⟩ := h
  refine ⟨Fin a.natAbs × T, inferInstance,
    fun z => ((decide (a < 0)) ^^ (p z.2).1,(p z.2).2),
    by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ hc,?_⟩
  intro x
  have he (b : Bool) : sign ((decide (a < 0)) ^^ b) =
      (if a < 0 then (-1:ℂ) else 1) * sign b := by
    cases b <;> by_cases ha : a < 0 <;> simp [ha,sign]
  simp only [Fintype.sum_prod_type,he,mul_assoc,← Finset.mul_sum,hp,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  by_cases ha : a < 0
  · rw [if_pos ha,neg_one_mul]
    rw [← Int.cast_natCast, ← Int.cast_neg, show -(a.natAbs : ℤ) = a by omega]
  · rw [if_neg ha,one_mul]
    rw [← Int.cast_natCast, show (a.natAbs : ℤ) = a by omega]

theorem Tickets.mulNat (h : Tickets F m f) (a : ℕ) :
    Tickets F (a*m) (fun x => a * f x) := by
  simpa using h.mulInt (a:ℤ)

theorem Tickets.atom (F : Y → X → ℂ) (y : Y) : Tickets F 1 (F y) :=
  ⟨Unit,inferInstance,fun _ => (false,y),by simp,fun _ => by simp [sign]⟩

theorem Tickets.add (hf : Tickets F m f) (hg : Tickets F n g) :
    Tickets F (m+n) (fun x => f x + g x) := by
  obtain ⟨T,ft,p,hc,hp⟩ := hf
  obtain ⟨U,fu,q,hd,hq⟩ := hg
  exact ⟨T ⊕ U,inferInstance,Sum.elim p q,by simp; omega,fun x => by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hp,hq]⟩

theorem Tickets.sub (hf : Tickets F m f) (hg : Tickets F n g) :
    Tickets F (m+n) (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mulInt (-1))

theorem Tickets.sum {A : Type} (S : Finset A) (c : A → ℕ) (v : A → X → ℂ)
    (h : ∀ i ∈ S, Tickets F (c i) (v i)) :
    Tickets F (∑ i ∈ S, c i) (fun x => ∑ i ∈ S, v i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Tickets.zero F
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The extra unused positions represent rejected choices. -/
def lookup (F : Y → X → ℂ) : Option (Bool × Y) → X → ℂ
  | none => fun _ => 0
  | some (b,y) => fun x => sign b * F y x

theorem Tickets.pack {A : Type} [Fintype A] (h : Tickets F m f) (hA : m ≤ Fintype.card A) :
    ∃ p : A → Option (Bool × Y), ∀ x, ∑ i, lookup F (p i) x = f x := by
  classical
  obtain ⟨T,ft,q,hc,hq⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hc.trans hA)
  let p := Function.extend e (fun t => some (q t)) (fun _ => none)
  refine ⟨p,fun x => ?_⟩
  rw [← hq x]
  refine Eq.trans (sum_subset (subset_univ (univ.image e)) ?_).symm ?_
  · intro a _ ha
    have hh : ¬∃ t, e t = a := by simpa using ha
    simp [p,hh,lookup]
  · rw [sum_image e.injective.injOn]
    exact sum_congr rfl fun t _ => by rw [show p (e t) = some (q t) from
        e.injective.extend_apply _ _ _]; rfl

end UnitaryQFT.Encoding
