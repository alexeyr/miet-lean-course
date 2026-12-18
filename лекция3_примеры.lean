import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Ring

/-! # Лекция 3. Рекурсия, равенства и структурная индукция

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.Finset.Fold Mathlib.Tactic.Ring`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture3

-- Слайд 2. Из проверки на примерах — к закону для всех списков
#eval ([1, 2] ++ [3]).map (· + 1)
#eval [1, 2].map (· + 1) ++ [3].map (· + 1)

-- Слайд 3. Как устроен список?
namespace ListDefinition

inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

end ListDefinition

-- Слайд 4. Определяем отображение по конструкторам
def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapL f xs

-- Слайд 5. Какие равенства следуют из определения?
example (f : Nat → Nat) (x : Nat) :
    mapL f [x] = [f x] := by
  rfl

-- Слайд 6. По какому аргументу вычисляется конкатенация?
def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

-- Слайд 7. Как выбрать переменную для индукции?
theorem mapL_append {α β : Type}
    (f : α → β) (xs ys : List α) :
    mapL f (xs ++ ys) = mapL f xs ++ mapL f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x :: mapL f (xs ++ ys) =
           f x :: (mapL f xs ++ mapL f ys)
    rw [ih]

-- Слайд 9. Сокращаем доказательство
example {α β : Type} (f : α → β) (xs ys : List α) :
    mapL f (xs ++ ys) = mapL f xs ++ mapL f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [mapL, ih]

-- Слайд 11. Проверяем решение
theorem appendNil {α : Type} (xs : List α) :
    xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ []) = x :: xs
    rw [ih]

-- Слайд 12. Когда равны две функции?
example {α : Type} :
    (fun xs : List α => xs ++ []) =
      (fun xs => xs) := by
  funext xs
  exact appendNil xs

-- Слайд 13. Как Lean выбирает правило экстенсиональности?
example {α : Type} :
    (fun xs : List α => xs ++ []) =
      (fun xs => xs) := by
  ext xs : 1
  exact appendNil xs

-- Слайд 14. Как проверить индекс перед обращением к списку?
def indexStatus (xs : List Nat) (i : Nat) :
    String :=
  if i < xs.length then "в списке" else "вне списка"

def getOrZero (xs : List Nat) (i : Nat) : Nat :=
  if h : i < xs.length then xs[i] else 0

-- Слайд 15. Как использовать равенство аргументов?
example (f : List Nat → Nat) (xs : List Nat) :
    f (xs ++ []) = f xs := by
  congr 1
  exact appendNil xs

-- Слайд 16. Что изменится, если дважды добавить один индекс?
#eval [2, 2, 5].sum
#eval ∑ k ∈ {2, 2, 5}, k

-- Упражнение: докажите утверждение с помощью Finset.induction_on.
-- example (s : Finset Nat) : (∑ _k ∈ s, 1) = s.card := by
--   induction s using Finset.induction_on with
--   | empty => sorry
--   | insert a s ha ih => sorry

-- Слайд 17. Как свернуть конечное множество?
#eval Finset.fold max 0 id {2, 5, 3}

-- Слайд 18. Сумма по конечному множеству
#eval 4 ∈ Finset.range 4
#eval ∑ k ∈ Finset.range 4, k

-- Слайд 19. Отделяем последнее слагаемое
example (f : Nat → ℝ) (n : Nat) :
    (∑ k ∈ Finset.range (n + 1), f k) =
    (∑ k ∈ Finset.range n, f k) + f n :=
  Finset.sum_range_succ f n

-- Слайд 20. Почему в сумме разностей остаются только края?
example (u : Nat → ℝ) (n : Nat) :
    (∑ k ∈ Finset.range n, (u (k+1) - u k)) =
      u n - u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- Слайд 22. Задаём отношение эквивалентности
def parity : Setoid Nat where
  r a b := a % 2 = b % 2
  iseqv := ⟨fun _ => rfl,
            fun h => h.symm,
            fun h₁ h₂ => h₁.trans h₂⟩

-- Слайд 23. Переходим от представителей к классам
def parityClass (n : Nat) : Quotient parity :=
  Quotient.mk parity n

example : parityClass 1 = parityClass 3 := by
  apply Quotient.sound
  change 1 % 2 = 3 % 2
  rfl

-- Слайд 24. Как задать функцию на классах?
def classRemainder : Quotient parity → Nat :=
  Quotient.lift (fun n : Nat => n % 2) (by
    intro a b hab
    exact hab)

-- Слайд 25. Почему каждый класс равен классу нуля или единицы?
example (q : Quotient parity) :
    q = parityClass 0 ∨ q = parityClass 1 := by
  induction q using Quotient.ind with
  | _ n =>
    cases Nat.mod_two_eq_zero_or_one n with
    | inl h => exact Or.inl (Quotient.sound h)
    | inr h => exact Or.inr (Quotient.sound h)

-- Слайд 27. Почему завершается алгоритм Евклида?
def euclid (a b : Nat) : Nat :=
  match b with
  | 0 => a
  | k + 1 => euclid (k + 1) (a % (k + 1))
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.zero_lt_succ _)

#eval euclid 48 18

end Lecture3
