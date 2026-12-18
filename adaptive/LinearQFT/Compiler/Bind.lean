import LinearQFT.Compiler.Simulation

/-!
The compositional step. Neither the continuation nor the number of
remaining steps needs to be known before the first measurement.
-/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {S : Bank} {F : Process A B}
  {G : F.Outcome → Process B C} {s : S.Profile} {t g r k m : ℕ}

namespace Refinement

def bind (a : Refinement S F) (b : ∀ i, a.J i → Refinement S (G i)) :
    Refinement S (F.bind G) where
  J i := Σ j : a.J i.1, (b i.1 j).J i.2
  op i j := (b i.1 j.1).op i.2 j.2 * a.op i.1 j.1
  coeff i j := a.coeff i.1 j.1 * (b i.1 j.1).coeff i.2 j.2
  next i j := (b i.1 j.1).next i.2 j.2
  left i j := (b i.1 j.1).left i.2 j.2

def reorder (a : Refinement S F) (b : ∀ i, a.J i → Refinement S (G i)) :
    (a.bind b).process.Outcome ≃
      (a.process.bind (fun x => (b x.1 x.2).process)).Outcome where
  toFun x := ⟨⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩⟩
  invFun x := ⟨⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Refinement

variable {a : Refinement S F} {b : ∀ i, a.J i → Refinement S (G i)}

theorem Valid.bind (h : Valid a s t g r)
    (u : ∀ i j, Valid (b i j) (a.next i j) (a.left i j) k m) :
    Valid (a.bind b) s t (g+k) (r+m) := by
  constructor
  · have hh := h.physical.bind (G := fun x : a.process.Outcome => (b x.1 x.2).process)
      (u := fun x : a.process.Outcome => (b x.1 x.2).cost (a.left x.1 x.2) k)
      (fun x => (u _ _).physical)
    refine (hh.rename (G := (a.bind b).process) (a.reorder b) (fun _ => rfl)).mono ?_
    rintro ⟨⟨i,l⟩,j,y⟩
    change g+stepPrice*(t-a.left i j)+(k+stepPrice*(a.left i j-(b i j).left l y)) ≤
      g+k+stepPrice*(t-(b i j).left l y)
    have := h.budget i j
    have := (u i j).budget l y
    unfold stepPrice
    omega
  · rintro ⟨i,l⟩ ⟨j,y⟩
    exact ((u i j).budget l y).trans (h.budget i j)
  · rintro ⟨i,l⟩ ⟨j,y⟩ he
    change a.coeff i j * (b i j).coeff l y ≠ 0 at he
    have h₁ := left_ne_zero_of_mul he
    have h₂ := right_ne_zero_of_mul he
    simp only [Refinement.bind,Process.bind]
    rw [Matrix.mul_assoc,h.exact i j h₁,Matrix.mul_smul,← Matrix.mul_assoc,
      (u i j).exact l y h₂,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  · rintro ⟨i,l⟩
    have hh := (h.moment i).bind (J := fun j => (b i j).J l)
      (u := fun j => (b i j).mass l) (z := fun j => (b i j).value l)
      (b := (4:ℝ)^m) (fun j => (u i j).moment l) (one_le_pow₀ (by norm_num))
    unfold Refinement.mass Refinement.value at *
    simpa only [Refinement.bind,norm_mul,mul_pow,
      pow_add,mul_assoc,mul_left_comm,mul_comm] using hh

theorem Sim.bind (h : Sim S F g r) (u : ∀ i, Sim S (G i) k m) :
    Sim S (F.bind G) (g+k) (r+m) := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  choose b hb using fun (i : F.Outcome) (j : a.J i) => u i (a.next i j) (a.left i j)
  exact ⟨a.bind b,ha.bind hb⟩

theorem Sim.seq {H : Process B C} (h : Sim S F g r) (u : Sim S H k m) :
    Sim S (F.seq H) (g+k) (r+m) := h.bind (G := fun _ => H) (fun _ => u)

end LinearQFT.Compiler
