import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Лекция 1. Вычисления, утверждения и доказательства

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Ring Mathlib.LinearAlgebra.Matrix.Defs`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture1

-- Слайд 2. Установка Lean в VS Code или VSCodium
-- Откройте папку курса в редакторе, затем этот файл.

-- Слайд 3. Первые команды в Lean Playground
#eval 2 + 3 * 4

#eval (2 + 3) * 4

#check (2 + 3) * 4

-- Слайд 4. Выражения, типы и универсумы
#check Nat

#check Type

-- Слайд 5. Вычитание и типы операндов
#check (2 : Int) - 7

#eval (2 : Int) - 7

#check 2 - 7

#eval 2 - 7

#eval (2 : Nat) - (7 : Int)

-- Слайд 6. Приведение типов
#check (2 : Nat) - (7 : Int)

-- Слайд 7. Определение функции
def addOne (n : Nat) : Nat :=
  n + 1

#eval addOne 4

-- Слайд 8. Применение и скобки
def square (n : Nat) : Nat := n * n

#eval square 3 + 1
#eval square (3 + 1)
#eval square (square 3)

-- Слайд 9. Функция как аргумент
def twiceNat (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#check twiceNat addOne
#eval twiceNat addOne 3

-- Слайд 10. Функция без имени
#eval twiceNat (fun n => n * 2) 3
#eval twiceNat (fun n => n + n + 1) 3

#eval twiceNat (· + 1) 3

-- Слайд 11. Какой тип нужен для двукратного применения?
def twice {α : Type} (f : α → α) (x : α) : α :=
  f (f x)

#eval twice addOne 10
#eval twice (fun b => !b) true

#eval twice (α := Nat) addOne 10

-- Слайд 12. Что именно проверяет Lean?
#eval twice addOne 3 = 5

#check twice addOne 3 = 5

example                 : twice addOne 3 = 5 := by rfl
theorem twice_addOne_3  : twice addOne 3 = 5 := by rfl

example : twice addOne 3 = 5 := twice_addOne_3

-- Замените 5 на 6 в #check и в формулировке теоремы. Что примет Lean?

-- Слайд 13. Из чего состоит доказательство
example (n : Nat) : addOne n = n + 1 := by
  rfl

-- Слайд 14. Читаем цель в InfoView
-- Поставьте курсор перед sorry, чтобы увидеть цель, затем замените sorry на rfl.

example (n : Nat) : addOne n = n + 1 := by
  sorry

example (n : Nat) : addOne n = n + 1 := by
  rfl

-- Слайд 15. От вычисления к общему утверждению
example {α : Type} (f : α → α) (x : α) :
    twice f x = f (f x) := by
  rfl

-- Слайд 16. Разбираем неудачную попытку
#eval twice addOne 3
#eval addOne 3

-- Слайд 17. Когда утверждение верно, а шаг не проходит
-- Раскомментируйте неудачную попытку и прочитайте сообщение Lean.

-- example (a b : Nat) : a + b = b + a := by
--   rfl

example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

example (a b : Nat) : a + b = b + a := by ac_rfl

-- Слайд 18. Как переписать выражение с помощью rw?
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  rw [pow_two]
  rw [add_mul, mul_add, mul_add, mul_comm b a,
      pow_two, pow_two, two_mul, add_mul,
      ← add_assoc, add_assoc (a * a)]

theorem pow_two (x : ℝ) : x ^ 2 = x * x := _root_.pow_two x

-- Слайд 19. Как применить каждое правило столько раз, сколько нужно?
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  simp [pow_two, add_mul, mul_add, two_mul,
    mul_comm b a, add_assoc]

-- Слайд 20. Как записать вычисление цепочкой равенств?
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := calc
  (a + b)^2 = (a + b) * (a + b) := pow_two _
  _ = a*a + a*b + (b*a + b*b) := by
    rw [add_mul, mul_add, mul_add]
  _ = a^2 + 2*a*b + b^2 := by
    simp [pow_two, two_mul, add_mul,
      mul_comm b a, add_assoc]

-- Слайд 21. Как не перечислять все равенства?
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

-- Верна ли эта формула для A B : Matrix (Fin 2) (Fin 2) ℝ?
-- Строки и столбцы индексируются значениями типа Fin 2: 0 и 1.

-- Слайд 22. Самостоятельно: два способа прибавить четыре
def addTwo (n : Nat) : Nat := n + 2

#eval twice addTwo 5

-- Слайд 23. Проверяем решения
example (n : Nat) :
    twice addTwo n = (n + 2) + 2 := by
  rfl

example (x : ℝ) : (x + 2) + 2 = x + 4 := by
  ring

end Lecture1
