import UnitaryQFT.Classical.GraphTest

/-! Choose the lexicographically first accepted graph. The existence
theorem for lifted graphs proves that the default is never needed on
a level of the cyclic checks. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product.Cyclic Finset

section
variable {X Y : Type} [Fintype X] [LinearOrder Y]

def first (key : X → Y) (inj : Function.Injective key)
    (ok : X → Bool) (fallback : X) : X :=
  letI : LinearOrder X := LinearOrder.lift' key inj
  let good := univ.filter (fun x => ok x = true)
  if h : good.Nonempty then good.min' h else fallback

theorem first_accepted (key : X → Y) (inj : Function.Injective key)
    (ok : X → Bool) (fallback : X) (h : ∃ x, ok x = true) :
    ok (first key inj ok fallback) = true := by
  letI : LinearOrder X := LinearOrder.lift' key inj
  let good := univ.filter (fun x => ok x = true)
  obtain ⟨x,hx⟩ := h
  have hn : good.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  rw [first,dif_pos hn]
  exact (mem_filter.mp (good.min'_mem hn)).2

end

variable {n p b k a : ℕ} [NeZero p] {C : Type}

def ports {V : Type} (f : Ports b → V) :=
  List.ofFn fun i : Fin 5 => List.ofFn fun j : Fin (degree b i) => f ⟨i,j⟩

theorem ports_injective {V : Type} : Function.Injective (ports (b:=b) (V:=V)) := by
  intro f g h
  funext e
  exact congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h) e.1)) e.2

def key (X : Config p b n) := ports fun e : Ports b =>
  List.ofFn fun i : Fin n => [(X.1 e i).val,(X.2 e i).val]

theorem key_injective : Function.Injective (key (p:=p) (b:=b) (n:=n)) := by
  intro X Y h
  have he (e : Ports b) (i : Fin n) :=
    congrFun (List.ofFn_injective (congrFun (ports_injective h) e)) i
  simp only [List.cons.injEq,and_true] at he
  refine Prod.ext ?_ ?_
  · funext e
    ext i
    exact (he e i).1
  · funext e i
    exact ZMod.val_injective p (he e i).2

def choose (p b n g : ℕ) [NeZero p] : Config p b n :=
  first key key_injective (test g) (fun _ => Equiv.refl _,fun _ _ => 0)

def graphs (p k : ℕ) [NeZero p] (C : Type) (n : ℕ) : Net p (2^k) (Fin n) C :=
  net (choose p (2^k) n (k^2)) C

theorem choose_correct {g : ℕ} (hn : 0 < n) (G : Net p b (Fin n) C) (h : G.Mix g) :
    (net (choose p b n g) C).Mix g := by
  apply (test_iff hn _ C).mp
  exact first_accepted _ _ _ _ ⟨strip G,(test_strip hn G).mpr h⟩

theorem graphs_correct {z : ℕ} (hk : 1048576 ≤ k) (ha : a = 2^z * (2^k)^2)
    (hp : p ≤ 2^(2*a)) (C : Type) : Port.mixing a (k^2) (graphs p k C) := by
  obtain ⟨G,hG⟩ := FixedLift.dyadic_graphs Base.graph_family.matchings hk ha hp C
  intro i
  have hn : 0 < half a i := by rw [half,ha]; positivity
  exact choose_correct hn _ (hG i)

end UnitaryQFT.Preprocessing.Graph
