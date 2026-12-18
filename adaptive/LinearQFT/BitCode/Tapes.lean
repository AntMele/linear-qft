import LinearQFT.BitCode.Primitives

/-! Concrete tape contents during the two graph queries. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

abbrev Stack := List Bool

def deck (i h x k a b w : Stack) : Tapes
  | .index => i
  | .size => h
  | .vertex => x
  | .edge => k
  | .first => a
  | .second => b
  | .workA => w
  | .workB => []

variable (i h x k a b w : Stack)

@[simp] theorem get_index : deck i h x k a b w .index = i := rfl
@[simp] theorem get_size : deck i h x k a b w .size = h := rfl
@[simp] theorem get_vertex : deck i h x k a b w .vertex = x := rfl
@[simp] theorem get_edge : deck i h x k a b w .edge = k := rfl
@[simp] theorem get_first : deck i h x k a b w .first = a := rfl
@[simp] theorem get_second : deck i h x k a b w .second = b := rfl
@[simp] theorem get_workA : deck i h x k a b w .workA = w := rfl
@[simp] theorem get_workB : deck i h x k a b w .workB = [] := rfl

@[simp] theorem set_index (l : Stack) :
    Function.update (deck i h x k a b w) .index l = deck l h x k a b w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_size (l : Stack) :
    Function.update (deck i h x k a b w) .size l = deck i l x k a b w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_vertex (l : Stack) :
    Function.update (deck i h x k a b w) .vertex l = deck i h l k a b w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_edge (l : Stack) :
    Function.update (deck i h x k a b w) .edge l = deck i h x l a b w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_first (l : Stack) :
    Function.update (deck i h x k a b w) .first l = deck i h x k l b w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_second (l : Stack) :
    Function.update (deck i h x k a b w) .second l = deck i h x k a l w := by
  funext t
  cases t <;> simp [deck]

@[simp] theorem set_workA (l : Stack) :
    Function.update (deck i h x k a b w) .workA l = deck i h x k a b l := by
  funext t
  cases t <;> simp [deck]

theorem init (p n v e : ℕ) :
    arguments p n v e = deck (encode p) (encode n) (encode v) (encode e) [] [] [] := by
  funext t
  cases t <;> rfl

end LinearQFT.BitCode
