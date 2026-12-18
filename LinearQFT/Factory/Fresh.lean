import LinearQFT.Factory.Ideal
import LinearQFT.Quantum.Ensemble

/-!
The actual input to a round is obtained by sampling twirl parameters.
We prove equality with a second ensemble given by the Fourier coefficients.
The latter is used for analysis only.
-/

noncomputable section
namespace LinearQFT

namespace Process
variable {A B I : Type} [Fintype I] [Fintype B] [DecidableEq B]

def prepare (P : Law I) (v : I → Ket A) (B : Type) [DecidableEq B] :
    Process B (A × B) :=
  mix P (fun i => single (prependKet B (v i)))

theorem prepare_tp [Fintype A] (P : Law I) (v : I → Ket A) (h : ∀ i, len (v i) = 1) :
    (prepare P v B).TP :=
  TP.mix P (fun i => TP.single (prepend_iso (h i)))

theorem prepare_act (P : Law I) (v : I → Ket A) (Y : Sq B) :
    (prepare P v B).act Y = tensor (ensemble P v) Y := by
  rw [prepare, mix_act, ensemble, average_tensor]
  simp only [single_act, prepend_act]

end Process

namespace Factory
open Resource Decoder Matrix Finset

variable {p m h : ℕ}

def randomCopy (p w : ℕ) (z : Pair p) := randomize z *ᵥ raw p w
def coins (p m : ℕ) := (Law.uniform (Pair p)).iid (Fin m)
def fresh (w : ℕ) (z : Wires p m) := bundle (fun i => randomCopy p w (z i))

theorem fresh_norm (w : ℕ) (z : Wires p m) : len (fresh w z) = 1 := by
  have he (a : Pair p) : len (randomCopy p w a) = 1 := by
    rw [randomCopy, randomize_iso, raw_norm]
  simp only [fresh, bundle_len, he, prod_const_one]

theorem single_ensemble (p w : ℕ) :
    ensemble (Law.uniform (Pair p)) (randomCopy p w) =
      ensemble (rawLaw p w) labeled := by
  have he : ensemble (Law.uniform (Pair p)) (randomCopy p w) = twirl (raw p w) := by
    unfold ensemble average twirl
    apply sum_congr rfl
    intro z _
    have hc : ((Law.uniform (Pair p)).mass z : ℂ) = invM p * invM p := by
      simp [Law.uniform, Pair, invM]
    rw [hc]
    rfl
  rw [he, twirl_eq]
  rfl

theorem batch_ensemble (p w m : ℕ) :
    ensemble (coins p m) (fresh w) = ensemble (batchLaw p w m) productState :=
  iid_congr (single_ensemble p w)

def seeds (p h : ℕ) := pairKet (clean p h) (clean p h)

@[simp] theorem seeds_norm (p h : ℕ) : len (seeds p h) = 1 := by
  simp [seeds, pair_len]

def regroup (p m h : ℕ) : Op (Wires p m × Checks p h) (Input p m h) :=
  perm (Equiv.prodAssoc _ _ _).symm

theorem regroup_iso (p m h : ℕ) : IsIso (regroup p m h) := perm_iso _

theorem regroup_ready (x : Batch p m) (h : ℕ) :
    regroup p m h *ᵥ pairKet (productState x) (seeds p h) = ready x h := by
  funext ⟨⟨a,b⟩,c⟩
  rw [regroup, perm_apply]
  simp [seeds, pairKet, ready, mul_assoc]

def controller (C : Code h) (p : ℕ) : Process (Wires p (4*h) × Checks p h) (Wires p (4*h)) :=
  (Process.single (regroup p (4*h) h)).seq (correcting C p)

theorem controller_tp (C : Code h) (p : ℕ) : (controller C p).TP :=
  (Process.TP.single (regroup_iso _ _ _)).seq (correcting_tp _ _)

def round (C : Code h) (p w : ℕ) : Process (Checks p h) (Wires p (4*h)) :=
  (Process.prepare (coins p (4*h)) (fresh w) (Checks p h)).seq (controller C p)

theorem round_tp (C : Code h) (p w : ℕ) : (round C p w).TP :=
  (Process.prepare_tp _ _ (fresh_norm w)).seq (controller_tp C p)

def component (C : Code h) (x : Batch p (4*h)) : Process (Checks p h) (Wires p (4*h)) :=
  (Process.single (prependKet (Checks p h) (productState x))).seq (controller C p)

theorem component_tp (C : Code h) (x : Batch p (4*h)) : (component C x).TP :=
  (Process.TP.single (prepend_iso (product_norm _))).seq (controller_tp C p)

theorem round_ensemble (C : Code h) (p w : ℕ) (X : Sq (Checks p h)) :
    (round C p w).act X = average (batchLaw p w (4*h)) (fun x => (component C x).act X) := by
  rw [round, Process.seq_act, Process.prepare_act, batch_ensemble, ensemble,
    average_tensor, Process.act_average]
  simp only [component, Process.seq_act, Process.single_act, prepend_act]

theorem component_correct (C : Code h) (x : Batch p (4*h)) (hx : correctable C x) :
    (component C x).act (pureState (seeds p h)) = pureState (clean p (4*h)) := by
  rw [component, Process.seq_act, Process.single_act, pure_evolve, prepend_product,
    controller, Process.seq_act, Process.single_act, pure_evolve, regroup_ready,
    ideal_correction C x hx]

end Factory
end LinearQFT
