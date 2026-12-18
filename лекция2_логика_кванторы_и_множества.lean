import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Логика, кванторы и множества" =>

# Логика, кванторы и множества

Программирование и доказательства на Lean 4

Лекция 2 · Алексей Романов

```lean -show
namespace LectureTwoSlides

```

# Что такое формальное доказательство?

В курсе логики вывод из гипотез — последовательность формул. Каждая строка — гипотеза, аксиома или следствие предыдущих строк по правилу вывода. Последняя строка — доказываемая формула.

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hp : P) (h : P → Q)
```

:::fragment
В Lean утверждение {lean}`P` имеет тип {lean}`Prop`. Доказательство {lean}`P` из данных гипотез — терм, которому в контексте этих гипотез правила типизации приписывают тип {lean}`P`.
:::

:::fragment
Например, из {lean}`P → Q` и {lean}`P` по правилу *modus ponens* выводим {lean}`Q`. Как записать этот шаг, если доказательства посылок названы {lean}`h` и {lean}`hp`?
:::

```lean -show
end
```

:::fragment
```lean -stretch
example (P Q : Prop) (h : P → Q) (hp : P) : Q :=
  h hp
```
:::

:::fragment
Каждое стандартное правило естественного вывода можно записать как теорему в Lean. Например, введению конъюнкции соответствует {name}`And.intro`, а выделению её левой части — {name}`And.left`.
:::

# Почему Lean принимает доказательство через ring?

```lean -stretch
theorem squareSum (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by ring
```

Предположим, в реализации {leanTactic}`ring` есть ошибка. Что произойдёт, если тактика предложит неправильное доказательство или доказательство другого равенства?

```lean -show
section
set_option linter.unusedVariables false
variable (a b : ℝ)
```

:::fragment
Тактика строит терм для произвольных {lean}`a` и {lean}`b`. Ядро проверяет, что терм корректно типизирован и его тип совпадает с утверждением теоремы с точностью до вычислений. Нарушение любого из этих условий приводит к отказу.
:::

```lean -show
end
```

:::fragment
```lean -stretch
#check squareSum 3 (-2)
```
:::

:::fragment
{lean}`squareSum 3 (-2)` — доказательство равенства для этой пары. Как узнать, какие аксиомы использованы в общем доказательстве?
:::

# Откуда взялось доказательство?

```lean -stretch
#print axioms squareSum
```

Lean перечисляет {name}`propext`, {name}`Classical.choice` и {name}`Quot.sound` (это 3 стандартные аксиомы Lean). Учитываются и аксиомы, использованные через библиотечные теоремы. Что изменится, если оставить пропуск?

:::fragment
```lean -stretch
theorem squareSumDraft (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by sorry

#print axioms squareSumDraft
```
:::

:::fragment
Появится {name}`sorryAx`. Мы доверяем правилам вывода, принятым аксиомам и реализации ядра. Сверить формулировку с исходной задачей предстоит нам.
:::

# Как дать нескольким теоремам общие параметры?

```lean -stretch
section  -- Можно и с именем: section S … end S.
variable (x y : ℝ)

theorem course_add_comm : x + y = y + x :=
  add_comm x y
end
```

```lean -show
section
set_option linter.unusedVariables false
variable (x y : ℝ)
```

За пределами секции имена {lean}`x` и {lean}`y` уже недоступны. Какой тип будет у теоремы?

```lean -show
end
```

:::fragment
```lean -stretch
#check course_add_comm
```
:::

:::fragment
{leanResult}`course_add_comm (x y : ℝ) : x + y = y + x`
:::

:::fragment
```lean -stretch
#check course_add_comm 1 2
```
:::

:::fragment
{leanResult}`course_add_comm 1 2 : 1 + 2 = 2 + 1`
:::

# Как доказать импликацию с помощью intro?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hp : P)
```

Доказательство [импликации](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/) {lean}`P → Q` — функция, которая принимает доказательство {lean}`P` и возвращает доказательство {lean}`Q`. Тактика {leanTactic}`intro hp` даёт аргументу имя {lean}`hp`. Теперь цель — {lean}`Q`.

```lean -stretch
example (P : Prop) : P → P := by
  -- !fragment 0
  intro hp
  -- !fragment 2
  exact hp
```

До первого шага цель — {leanResult}`⊢ P → P`. Что покажет InfoView после {leanTactic}`intro hp`?

:::fragment (index := 1)
```
P : Prop
hp : P
⊢ P
```
:::

:::fragment (index := 2)
Цель уже доказана гипотезой {lean}`hp`. Команда {leanTactic}`exact hp` предъявляет это доказательство и закрывает цель.
:::

```lean -show
end
```

# Конъюнкция: какие доказательства нужны для «и»?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (h : P ∧ Q)
```

Доказательство [конъюнкции](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#And___intro) {lean}`P ∧ Q` — пара доказательств {lean}`P` и {lean}`Q`. Если {lean}`h` : {lean}`P ∧ Q`, то {lean}`h.left` (или {lean}`And.left h`) доказывает {lean}`P`, а {lean}`h.right` — {lean}`Q`. Как собрать из них доказательство {lean}`Q ∧ P`?

```lean -stretch
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  -- !fragment
  And.intro h.right h.left
```

:::fragment
Краткая запись — {lean (type := "Q ∧ P")}`⟨h.right, h.left⟩`. Угловые скобки позволяют опустить имя конструктора. Для конъюнкции это {name}`And.intro`.
:::

:::fragment
```lean -stretch
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.right
  · exact h.left
```

Тактика {leanTactic}`constructor` создаёт цели {lean}`Q` и {lean}`P`. Каждый блок с `·` доказывает одну из них.

:::

```lean -show
end
```

:::fragment
Для `⟨` введите {leanInput}`\<`, для `⟩` — {leanInput}`\>`, для `∧` — {leanInput}`\and`. Для ввода `·` используйте {leanInput}`\.` или {leanInput}`\dot`.
:::

# Как развернуть доказательство перестановки конъюнктов?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (h : P ∧ Q) (hp : P) (hq : Q)
```

Раньше мы записали {lean}`And.intro h.right h.left`. Распишем то же рассуждение по шагам. Какие два факта следуют из {lean}`h`?

```lean -stretch
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  -- !fragment 0
  have hp : P := h.left
  have hq : Q := h.right
  -- !fragment 1
  show Q ∧ P from And.intro hq hp
```

:::fragment (index := 0)
С помощью {leanTactic}`have` даём имена двум доказательствам. В каком порядке их нужно передать конструктору?
:::

:::fragment (index := 1)
В последней строке явно указано заключение {lean}`Q ∧ P`. Можно закончить просто термом {lean}`And.intro hq hp`.
:::

```lean -show
end
```

# Дизъюнкция: как доказать «или» и как его использовать?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hp : P) (hq : Q) (h : P ∨ Q)
```

Для цели {lean}`P ∨ Q` достаточно доказать одну сторону. Из {lean}`hp` : {lean}`P` получаем {lean (type := "P ∨ Q")}`Or.inl hp`, из {lean}`hq` : {lean}`Q` — {lean (type := "P ∨ Q")}`Or.inr hq`. Если дана гипотеза {lean}`h` : {lean}`P ∨ Q`, какая из сторон доказана?

```lean -stretch
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  -- !fragment 0
  cases h with
  | inl hp => exact Or.inr hp
  -- !fragment 1
  | inr hq => exact Or.inl hq
```

:::fragment (index := 0)
{leanTactic}`cases` разбирает оба случая. В первой ветви есть доказательство {lean}`P`. Почему для цели {lean}`Q ∨ P` нужен именно {name}`Or.inr`?
:::

:::fragment (index := 0)
Если написать {lean (type := "Q ∨ P")}`.inr hp`, Lean выведет имя {name}`Or` по ожидаемому типу.
:::

```lean -show
end
```

:::fragment
Для ввода [дизъюнкции](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Or___inl) `∨` используйте {leanInput}`\or`.
:::

# Отрицание: как доказать «ни P, ни Q»?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q) (h : P ∨ Q)
```

[Отрицание](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Not) {lean}`¬ P` означает {lean}`P → False`. Доказательство отрицания принимает доказательство {lean}`P` и выводит противоречие.

Пусть {lean}`hnp` : {lean}`¬ P` и {lean}`hnq` : {lean}`¬ Q`. Как доказать {lean}`¬ (P ∨ Q)`? Какой будет цель после {leanTactic}`intro h`?

:::fragment
{leanResult}`h : P ∨ Q` и {leanResult}`⊢ False`. Разберите {lean}`h` по случаям. Какую гипотезу можно применить в каждой ветви?
:::

```lean -show
end
```

:::fragment
```lean -stretch
example (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q) :
    ¬ (P ∨ Q) := by
  intro h
  cases h with
  | inl hp => exact hnp hp
  | inr hq => exact hnq hq
```
:::

:::fragment
Для ввода `¬` используйте {leanInput}`\not`.
:::

# Классическая логика: как снять двойное отрицание?

Все рассмотренные до сих пор законы логических связок верны в [интуиционистской (конструктивной) логике](https://en.wikipedia.org/wiki/Intuitionistic_logic). Из доказательства утверждения можно получить доказательство его двойного отрицания. А как пойти в обратную сторону?

```lean -stretch
example (P : Prop) (hnn : ¬ ¬ P) : P := by
  -- !fragment 0
  cases Classical.em P with
  -- !fragment 1
  | inl hp => exact hp
  -- !fragment 2
  | inr hnp => exact False.elim (hnn hnp)
```

```lean -show
section
set_option linter.unusedVariables false
variable (P : Prop) (hnn : ¬ ¬ P) (hnp : ¬ P)
```

:::fragment (index := 0)
Классический шаг — закон исключённого третьего. Для любого утверждения {lean}`P` лемма {name}`Classical.em` даёт {lean}`P ∨ ¬ P`. Что докажет цель в каждом случае?
:::

:::fragment (index := 2)
Во второй ветви {lean}`hnn hnp` даёт противоречие. Из него {name}`False.elim` позволяет вывести любое утверждение.
:::

:::fragment (index := 3)
Ту же цель сразу доказывает {lean}`Classical.byContradiction hnn`. Лемма принимает {lean}`¬ P → False` и возвращает доказательство {lean}`P`. [Документация Classical](https://lean-lang.org/doc/api/Init/Classical.html#Classical.byContradiction).
:::

```lean -show
end
```

# Равносильность: что нужно доказать в обе стороны?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (h : P ↔ Q) (e : P = Q)
```

{lean}`P ↔ Q` означает, что из {lean}`P` следует {lean}`Q` и из {lean}`Q` следует {lean}`P`. Возьмём пример: почему {lean}`P ∧ P` равносильно {lean}`P`? Какое направление использует проекцию, а какое — конструктор?

```lean -stretch
theorem andSelf (P : Prop) : (P ∧ P) ↔ P := by
  -- !fragment
  constructor
  -- Какие две цели появились?
  -- !fragment
  · intro h
    exact h.left
  -- !fragment
  · intro hp
    exact And.intro hp hp
```

:::fragment
У доказанной [равносильности](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Iff___intro) {lean}`h` поле {lean}`h.mp` даёт прямую импликацию, а {lean}`h.mpr` — обратную.
:::

:::fragment
Для утверждений равносильность даёт равенство и наоборот. Из {lean}`h` : {lean}`P ↔ Q` получаем {lean}`propext h` : {lean}`P = Q`, а из {lean}`e` : {lean}`P = Q` — {lean}`Iff.of_eq e` : {lean}`P ↔ Q`.

В цепочках {lean (type := "P ↔ Q")}`calc/- !hide -/ P ↔ Q := h /- !end hide -/` можно использовать {lean}`P ↔ Q`, а для импликации — {lean}`P ≤ Q` (то есть {lean}`P → Q`).
:::

```lean -show
end
```

:::fragment
Для ввода `↔` используйте {leanInput}`\iff`.
:::

# Как записать те же доказательства термами?

:::fragment (index := 0)
```lean -stretch
example (P : Prop) : P → P :=
  -- !fragment 1
  fun hp => hp
```
:::

:::fragment (index := 2)
```lean -stretch
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  -- !fragment 3
  match h with
  | .inl hp => .inr hp
  | .inr hq => .inl hq
```
:::

:::fragment (index := 4)
```lean -stretch
example (P : Prop) : (P ∧ P) ↔ P :=
  -- !fragment 5
  Iff.intro
    (fun h => h.left)
    (fun hp => And.intro hp hp)
```
:::

:::fragment (index := 5)
{name}`Iff.intro` принимает две функции — по одной для каждого направления. В обоих случаях можно написать `.intro` или использовать `⟨…⟩`. Имена {name}`Iff` и {name}`And` оставлены для ясности.
:::

# Как построить доказательство по его типу?

```lean -stretch
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R :=
  -- !fragment 4
  fun f g hp => g (f hp)
```

```lean -show
section
set_option linter.unusedVariables false
variable (P Q R : Prop) (f : P → Q) (g : Q → R)
```

:::fragment (index := 0)
Если цель — тип функции, вводим аргумент и строим её тело. Так вводим три аргумента в {lean (type := "(P → Q) → (Q → R) → P → R")}`fun f g hp => ?_`. Цель теперь — {lean}`R`.
:::

:::fragment (index := 1)
Выбираем функцию с нужным типом результата и строим каждый её аргумент теми же шагами. Здесь подходит {fragment (index := 2)}[{lean}`(g : Q → R)`. В {lean (type := "(P → Q) → (Q → R) → P → R")}`fun f g hp => g ?_` цель — {lean}`Q`.]
:::

:::fragment (index := 3)
{lean (type := "(P → Q) → (Q → R) → P → R")}`fun f g hp => g (f ?_)` — поскольку {lean}`(f : P → Q)`, осталось доказать {lean}`P`. Какую гипотезу подставим?
:::

:::fragment (index := 5)
Если у типа цели один конструктор, попробуем применить его и построить каждый аргумент. Например, для цели {lean}`P ∧ Q` пишем {lean (type := "P ∧ Q")}`And.intro ?_ ?_`. В первый пропуск подставляем доказательство {lean}`P`, во второй — {lean}`Q`.
:::

```lean -show
end
```

# Как доказать утверждение для каждого числа?

[Введение `∀`](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Quantifiers/#The-Lean-Language-Reference--Basic-Propositions--Quantifiers). Доказательство {lean}`∀ x : ℝ, x ≤ x` — функция, которая принимает число и возвращает доказательство неравенства для этого числа. Тип результата зависит от аргумента.

Заметьте аналогию с импликацией.

```lean -stretch
example : ∀ x : ℝ, x ≤ x := by
  -- !fragment
  intro x
  -- !fragment
  exact le_rfl
```

:::fragment
После {leanTactic}`intro x` цель — {leanResult}`⊢ x ≤ x`. Почему доказательство подходит для любого числа?
:::

:::fragment
Для ввода `∀` используйте {leanInput}`\forall` или {leanInput}`\all`.
:::

# Как найти лемму по цели?

Как закончить предыдущее доказательство, если мы не знаем имени леммы о рефлексивности?

```lean -stretch
example : ∀ x : ℝ, x ≤ x := by
  intro x
  -- !fragment 0
  exact?
```

:::fragment (index := 0)
Тактика {leanTactic}`exact?` ищет лемму, которая закроет цель с помощью гипотез.
:::

:::fragment (index := 1)
В InfoView нажмите на предложение {leanResult}`exact Std.IsPreorder.le_refl x`, чтобы вставить его в доказательство.
:::

:::fragment (index := 2)
[Тактики поиска](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#library-search): {leanTactic}`apply?` может оставить подцели, а {leanTactic}`rw?` ищет правило для переписывания. В [Loogle](https://loogle.lean-lang.org/) можно искать по форме утверждения без открытой цели.
:::

:::notes
```lean -stretch
example (x : ℝ) : x ≤ x := by
  apply?

example (x y : ℝ) (h : x = y) : x + 1 = y + 1 := by
  rw?
```
:::

# Как использовать утверждение о всеобщности

```lean -show
section
set_option linter.unusedVariables false
variable (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x)
```

Пусть функция {lean}`f` нечётна. Докажем, что {lean}`f 0 = 0`. Какое значение подставим в условие нечётности?

```lean -stretch
example (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x) :
    f 0 = 0 := by
  -- !fragment 0
  have h0 := h 0
  -- !fragment 1
  rw [neg_zero] at h0
  exact CharZero.eq_neg_self_iff.mp h0
```

:::fragment (index := 0)
*Устранение `∀`.* Доказательство {lean}`h 0` имеет тип {lean}`f (-0) = -f 0`. Что получится слева при замене {lean (type := "ℝ")}`-0` на ноль?
:::

:::fragment (index := 1)
Без `at` тактика {leanTactic}`rw` применяет правило только к цели. Команда {leanTactic}`rw [neg_zero] at h0` переписывает гипотезу: теперь её тип — {lean}`f 0 = -f 0`. С `at *` тактика ищет подходящие вхождения во всех гипотезах и в цели.

Единственное вещественное число, равное своему противоположному, — ноль. Это даёт {lean}`f 0 = 0`.
:::

```lean -show
end
```

# Как доказать, что такое число существует?

```lean -show
section
set_option linter.unusedVariables false
variable {α : Type} (P : α → Prop) (a : α)
```

[Введение `∃`](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Quantifiers/#Exists___intro). Доказательство {lean}`∃ x, P x` — это пара из свидетеля (значения {lean}`a`, для которого верно {lean}`P a`) и доказательства {lean}`P a`.

```lean -show
end
```

Каким числом можно подтвердить, что существует положительное вещественное число?

```lean -stretch
example : ∃ x : ℝ, 0 < x := by
  -- !fragment 0
  refine ⟨1, ?_⟩
  -- !fragment 1
  exact zero_lt_one
```

:::fragment (index := 0)
{leanTactic}`refine ⟨1, ?_⟩` задаёт часть доказательства. Свидетель — число 1, а на месте `?_` остаётся цель {lean}`(0 : ℝ) < 1`. Если подцелей несколько, им можно дать имена (`?pos` вместо `?_`) и выбрать нужную командой `case pos => …`.

Можно также начать с {lean (type := "∃ x : ℝ, 0 < x")}`by use 1/- !hide -/; exact zero_lt_one /- !end hide -/`. Тактика подставляет выбранного свидетеля в условие существования. Остаётся та же цель.
:::

:::fragment
Для `∃` введите {leanInput}`\exists` или {leanInput}`\ex`.
:::

# Как использовать гипотезу существования?

*Устранение `∃`.* Между двумя числами есть третье. Что из этого следует о самих двух числах?

```lean -stretch
example (a b : ℝ) (h : ∃ x : ℝ, a < x ∧ x < b) :
  -- !fragment 0
    a < b := by
  -- !fragment 1
  obtain ⟨x, hx⟩ := h
  -- !fragment 2
  exact lt_trans hx.left hx.right
```

```lean -show
section
set_option linter.unusedVariables false
variable (a b x : ℝ) (h : ∃ t : ℝ, a < t ∧ t < b) (hx : a < x ∧ x < b)
```

:::fragment (index := 1)
Тактика {leanTactic}`obtain ⟨x, hx⟩ := h` разбирает гипотезу {lean}`h` по образцу {lean (type := "∃ t : ℝ, a < t ∧ t < b")}`⟨x, hx⟩`. В контексте появляются свидетель {lean}`x` : {lean}`ℝ` и доказательство {lean}`hx` : {lean}`a < x ∧ x < b`. Как из этих двух неравенств получить {lean}`a < b`?
:::

:::fragment (index := 2)
Лемма {name}`lt_trans` применяет транзитивность к неравенствам {lean}`hx.left` и {lean}`hx.right`.
:::

```lean -show
end
```

# Как сочетаются «для каждого» и «существует»?

В конце первой лекции мы спросили, каков тип утверждения «у каждого вещественного числа есть число больше него».

```lean -stretch
#check ∀ x : ℝ, ∃ y : ℝ, x < y
```

:::fragment (index := 0)
Тип утверждения — {leanResult}`Prop`. Какое правило применим первым? От какого числа может зависеть выбор свидетеля?
:::

:::fragment (index := 1)
```lean -stretch
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  -- !fragment 2
  use x + 1
  -- !fragment 3
  exact lt_add_of_pos_right x zero_lt_one
```
:::

```lean -show
section
set_option linter.unusedVariables false
variable (x : ℝ)
```

:::fragment (index := 2)
Для произвольного {lean}`x` берём свидетеля {lean}`x + 1`. Какую цель оставляет {leanTactic}`use x + 1`?
:::

:::fragment (index := 3)
{leanResult}`⊢ x < x + 1`. Лемма {name}`lt_add_of_pos_right` использует положительность слагаемого справа. Её даёт {name}`zero_lt_one`.
:::

```lean -show
end
```

# Какая граница подойдёт сразу для всех аргументов?

```lean -stretch
def BoundedAbove (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℝ, f x ≤ M
```

```lean -show
section
set_option linter.unusedVariables false
variable (f : ℝ → ℝ) (M x : ℝ)
```

{lean}`BoundedAbove` : {lean}`(ℝ → ℝ) → Prop` — предикат на функциях из ℝ в ℝ. Каждой функции {lean}`f` он сопоставляет утверждение «{lean}`f` ограничена сверху».

:::fragment (index := 0)
Сначала выбираем одно число {lean}`M`. Какое бы {lean}`x` нам затем ни дали, значение {lean}`f x` должно быть не больше этого числа.
:::

:::fragment (index := 1)
Какую границу можно взять для постоянной функции? Обязана ли граница быть наименьшей?
:::

```lean -show
end
```

:::fragment (index := 2)
```lean -stretch
theorem constBound (c : ℝ) :
    BoundedAbove (fun _ => c) := by
  -- !fragment 3
  use c
  intro x
  exact le_rfl
```
:::

```lean -show
section
set_option linter.unusedVariables false
variable (c x : ℝ)
```

:::fragment (index := 3)
После выбора границы {lean}`c` для каждого {lean}`x` остаётся доказать {lean}`c ≤ c`.
:::

:::fragment
При {lean}`c = 3` подойдёт и граница 4.
:::

```lean -show
end
```

# Что изменится, если переставить кванторы?

```lean -stretch
example (f : ℝ → ℝ) :
    ∀ x : ℝ, ∃ M : ℝ, f x ≤ M := by
  intro x
  exact ⟨f x, le_rfl⟩
```

```lean -show
section
set_option linter.unusedVariables false
variable (f : ℝ → ℝ) (M x : ℝ)
```

:::fragment
Здесь {lean}`x` известен в момент выбора {lean}`M`. Поэтому свидетель {lean}`f x` работает даже для функции {lean (type := "ℝ → ℝ")}`fun x => x`. Есть ли у неё одна верхняя граница?
:::

:::fragment
Для любой предложенной границы {lean}`M` возьмём {lean}`x = M + 1`. Утверждение с переставленными кванторами доказано верно, но оно выражает другое свойство.
:::

```lean -show
end
```

# Как использовать ограниченность в точке?

```lean -show
-- Для файла примеров
section
```

```lean -stretch
variable (f : ℝ → ℝ)

example (hf : BoundedAbove f) :
    ∃ M : ℝ, f 0 ≤ M := by
  -- !fragment
  obtain ⟨M, hM⟩ := hf
  -- !fragment
  exact ⟨M, hM 0⟩
```

```lean -show
section
set_option linter.unusedVariables false
variable (M x : ℝ) (hM : ∀ x, f x ≤ M)
```

:::fragment
Для новой цели подходит то же число {lean}`M`. Какую часть гипотезы мы использовали только при {lean}`x = 0`?
:::

```lean -show
end
```

# Прямое доказательство: что следует из гипотезы?

```lean -show
section
set_option linter.unusedVariables false
variable (M : ℝ) (hM : ∀ x, f x ≤ M)
```

Докажем то же утверждение, рассуждая от гипотезы к цели. Что следует из {lean}`hM`, если взять {lean (type := "ℝ")}`0` в качестве аргумента?

```lean -show
end
```

```lean -stretch
example (hf : BoundedAbove f) :
    ∃ M : ℝ, f 0 ≤ M :=
  match hf with
  | ⟨M, hM⟩ =>
    -- !fragment
    have h0 : f 0 ≤ M := hM 0
    -- !fragment
    ⟨M, h0⟩
```

:::fragment
Разбор по образцу даёт свидетеля и его свойство (устранение `∃`). Подставляем ноль (устранение `∀`) и предъявляем того же свидетеля с новой оценкой (введение `∃`).
:::

# Какие шаги можно поручить тактике tauto?

Тактика {leanTactic}`tauto` доказывает тавтологии классической логики высказываний. Вспомните, как мы доказывали равносильность вручную.

```lean -stretch
example (P : Prop) : (P ∧ P) ↔ P := by
  -- !fragment
  tauto
```

[Тактика](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Tauto.html#Mathlib.Tactic.Tauto.tauto) вводит переменную для цели с `∀`, разбирает гипотезу с `∃` и может подобрать свидетеля для цели с `∃`. Какой свидетель из гипотезы подойдёт для цели?

```lean -stretch
example (α : Type) (P Q : α → Prop)
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  -- !fragment
  tauto
```

# Множество всех верхних границ

```lean -stretch
def upperBoundsOf (u : ℝ → ℝ) : Set ℝ :=
  {M | ∀ x, u x ≤ M}

example :
    BoundedAbove f ↔ (upperBoundsOf f).Nonempty :=
  Iff.rfl
```

В Lean {lean}`Set ℝ` — структура с единственным полем {name}`Set.Mem` типа {lean}`ℝ → Prop`. Условие после вертикальной черты задаёт этот предикат принадлежности.

:::fragment
Тип элементов этого множества — {lean}`{M : ℝ // M ∈ upperBoundsOf f}`. Его элемент состоит из числа и доказательства того, что это верхняя граница.
:::

:::fragment
Прочитайте {lean}`3 ∈ upperBoundsOf f`. Как опровергнуть это утверждение, сделав одно измерение?
:::

```lean -show
section
set_option linter.unusedVariables false
variable (x : ℝ)
```

:::fragment
Достаточно найти {lean}`x`, для которого {lean}`3 < f x`. После раскрытия определений с обеих сторон записано одно условие.
:::

```lean -show
end
```

# В какую сторону направлено включение?

```lean -show
section
set_option linter.unusedVariables false
variable (g : ℝ → ℝ) (x : ℝ)
```

Пусть {lean}`f x ≤ g x` при каждом {lean}`x`. Верхняя граница какой функции заведомо ограничивает и другую?

```lean -show
end
```

:::fragment
```lean -stretch
variable (g : ℝ → ℝ)

theorem boundsSubset (h : ∀ x, f x ≤ g x) :
    upperBoundsOf g ⊆ upperBoundsOf f := by
  intro M hM x
  exact le_trans (h x) (hM x)
```
:::

```lean -show
section
set_option linter.unusedVariables false
variable (M x : ℝ) (hM : ∀ x, g x ≤ M)
```

:::fragment
{lean}`M` — произвольный элемент {lean}`upperBoundsOf g`, то есть верхняя граница функции {lean}`g`. Гипотеза {lean}`hM` даёт {lean}`g x ≤ M`. Из {lean}`f x ≤ g x` и {lean}`g x ≤ M` следует {lean}`f x ≤ M`, поэтому граница подходит для {lean}`f`.
:::

```lean -show
end
```

# Чем ограничить сумму двух функций?

```lean -show
section
set_option linter.unusedVariables false
variable (hf : BoundedAbove f) (hg : BoundedAbove g) (M N x : ℝ)
```

Пусть {lean}`hf` : {lean}`BoundedAbove f` и {lean}`hg` : {lean}`BoundedAbove g`. Требуется доказать {lean}`BoundedAbove (fun x => f x + g x)`.

:::fragment
1. Какие данные нужно извлечь из {lean}`hf` и {lean}`hg`?
2. Когда можно выбрать границу для суммы?
3. Как получить оценку в произвольной точке?
:::

:::fragment
Возьмём границы {lean}`M` и {lean}`N`. Для любого {lean}`x` из {lean}`f x ≤ M` и {lean}`g x ≤ N` следует {lean}`f x + g x ≤ M + N`. Выбор {lean}`M + N` от {lean}`x` не зависит.
:::

```lean -show
end
```

# Записываем доказательство в Lean

```lean -stretch
theorem sumBound
    (hf : BoundedAbove f) (hg : BoundedAbove g) :
    BoundedAbove (fun x => f x + g x) := by
  -- !fragment 0
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  -- !fragment 1
  use M + N
  -- !fragment 2
  simp
  -- !fragment 3
  intro x
  -- !fragment 4
  have hfx : f x ≤ M := hM x
  -- !fragment 5
  exact add_le_add hfx (hN x)
```

:::fragment (index := 2)
Доказательство работает и без {leanTactic}`simp`. Этот шаг упрощает запись цели под квантором.
:::

:::fragment (index := 3)
Щёлкните по {leanTactic}`intro x` и прочитайте цель.
:::

```lean -show
section
variable (x : ℝ)
```

:::fragment (index := 4)
После {leanTactic}`have` в контексте появится имя для оценки {lean}`f x`. Какой тип имеет второй аргумент {name}`add_le_add`?
:::

```lean -show
end
```

# Что если функция не ограничена?

Покажем, что тождественная функция не ограничена.

```lean -show
section
set_option linter.unusedVariables false
variable (M : ℝ)
```

:::fragment
Предположим, что у тождественной функции есть верхняя граница {lean}`M`. В какой точке значение функции окажется больше этой границы?
:::

```lean -show
end
```

:::fragment
```lean -stretch
example : ¬ BoundedAbove (fun x : ℝ => x) := by
  intro h
  obtain ⟨M, hM⟩ := h
  have hle : M + 1 ≤ M := hM (M + 1)
  have hlt : M < M + 1 :=
    lt_add_of_pos_right M zero_lt_one
  exact (not_lt_of_ge hle) hlt
```
:::

:::fragment
Какая строка потребовала, чтобы одна и та же граница подходила для *всех* аргументов?
:::

# Самостоятельно: прибавляем константу

```lean -show
-- Для файла примеров
-- Докажите BoundedAbove (fun x => f x + c), если hf : BoundedAbove f и c : ℝ.
-- Сначала выберите границу явно, затем попробуйте применить sumBound и constBound.
```

```lean -show
section
set_option linter.unusedVariables false
variable (hf : BoundedAbove f) (M x c : ℝ) (hM : ∀ x, f x ≤ M)
```

Пусть {lean}`hf` : {lean}`BoundedAbove f` и {lean}`c` : {lean}`ℝ`. Докажите ограниченность функции {lean}`fun x => f x + c`.

1. Напишите доказательство с явным выбором свидетеля.
2. Используйте {name}`sumBound` и {name}`constBound`, чтобы решить ту же задачу одной строкой.

:::fragment
Если {lean}`M` ограничивает {lean}`f`, какую оценку даст {lean}`add_le_add (hM x) (le_refl c)`? Нужно ли знать знак {lean}`c`?
:::

```lean -show
end
```

# Проверяем решения

```lean -stretch
example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) := by
  obtain ⟨M, hM⟩ := hf
  use M + c
  intro x
  exact add_le_add (hM x) (le_refl c)
```

:::fragment
```lean -stretch
example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) :=
  sumBound f (fun _ => c) hf (constBound c)
```
:::

```lean -show
-- Для файла примеров
end
```

# Как выбрать следующий шаг доказательства?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (α : Type) (A : α → Prop) (a b : α) (hp : P) (hn : ¬ P)
```

```html
<style>
.reveal .tactic-cheatsheet { font-size: 0.94em; }
.reveal .tactic-cheatsheet p { margin: 0; }
.reveal .tactic-cheatsheet .hypothesis { display: inline-block; white-space: nowrap; }
.reveal .tactic-cheatsheet tr > :first-child { min-width: 9.25em; white-space: nowrap; }
.reveal .tactic-cheatsheet tr > :nth-child(2) { width: 39.5%; }
.reveal .tactic-cheatsheet :is(td, th) { padding: .12em .5em; }
</style>
```

::::class "tactic-cheatsheet"
:::table +colHeaders +stripedRows (cellGap := "0.12em 0.6em")
*
  * Утверждение
  * Если это цель
  * Если это гипотеза $`h`
*
  * {lean}`True` [§ 3.3.3](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#negation-and-falsity)
  * {leanTactic}`trivial`
  * Можно пропустить
*
  * {lean}`False` [§ 3.3.3](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#negation-and-falsity)
  * Для некоторого {lean}`P` получите {class "hypothesis"}[{lean}`hp` : {lean}`P`] и {class "hypothesis"}[{lean}`hn` : {lean}`¬ P`]. Затем {leanTactic}`exact hn hp`.
  * {leanTactic}`cases h` закрывает любую цель
*
  * {lean}`P → Q` [§ 3.3](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#propositional-logic)
  * {leanTactic}`intro hp`
  * {leanTactic}`apply h` сводит цель {lean}`Q` к {lean}`P`
*
  * {lean}`¬ P` [§ 3.3.3](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#negation-and-falsity)
  * {leanTactic}`intro hp`, цель — {lean}`False`
  * {leanTactic}`apply h` сводит цель {lean}`False` к {lean}`P`
*
  * {lean}`P ∧ Q` [§ 3.3.1](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#conjunction)
  * {leanTactic}`constructor`
  * {leanTactic}`obtain ⟨hp, hq⟩ := h`
*
  * {lean}`P ∨ Q` [§ 3.3.2](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#disjunction)
  * {leanTactic}`left` или {leanTactic}`right`
  * {leanTactic}`cases h` — две ветви
*
  * {lean}`P ↔ Q` [§ 3.3.4](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#logical-equivalence)
  * {leanTactic}`constructor` — оба направления
  * {leanTactic}`rw [h]` заменяет {lean}`P` на {lean}`Q`{html}`<br>`{leanTactic}`rw [← h]` заменяет {lean}`Q` на {lean}`P`
*
  * {lean}`∀ x, A x` [§ 4.1](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/#the-universal-quantifier)
  * {leanTactic}`intro x`
  * {leanTactic}`have ha := h a`
*
  * {lean}`∃ x, A x` [§ 4.4](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/#the-existential-quantifier)
  * {leanTactic}`use a`
  * {leanTactic}`obtain ⟨x, hx⟩ := h`
*
  * {lean}`a = b` [§ 4.2](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/#equality)
  * {leanTactic}`rfl`, если стороны равны по определению
  * {leanTactic}`rw [h]` заменяет {lean}`a` на {lean}`b`{html}`<br>`{leanTactic}`rw [← h]` заменяет {lean}`b` на {lean}`a`

:::
::::

:::notes
```lean -stretch
section
variable {P Q : Prop} {α : Type} {A : α → Prop} {a b : α}

example : True := by trivial
example (h : False) : P := by cases h
example (hp : P) (hn : ¬ P) : False := by
  exact hn hp
example : P → P := by
  intro hp
  exact hp
example (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
example (h : ¬ P) (hp : P) : False := by
  apply h
  exact hp
example (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp
example (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => right; exact hp
  | inr hq => left; exact hq
example (h : P ↔ Q) (hq : Q) : P := by
  rw [h]
  exact hq
example (h : P ↔ Q) (hp : P) : Q := by
  rw [← h]
  exact hp
example (h : ∀ x, A x) (a b : α) : A a ∧ A b := by
  have ha := h a
  exact ⟨ha, h b⟩
example (h : ∃ x, A x) : ∃ x, A x := by
  obtain ⟨x, hx⟩ := h
  use x
example (a : α) (ha : A a) : ∃ x, A x := by
  use a
example (h : a = b) (hb : A b) : A a := by
  rw [h]
  exact hb
example : ∀ x : α, x = x := by
  intro x
  rfl
end
```
:::

```lean -show
end
```

# Как записать доказательство термом?

```lean -show
section
set_option linter.unusedVariables false
variable {P Q R : Prop} {α : Type} {A : α → Prop} {a b : α}
variable (hr : R) (hp : P) (hq : Q) (hn : ¬ P) (hf : False) (ha : A a)
variable (hpq : P → Q) (hqp : Q → P) (hAnd : P ∧ Q) (hOr : P ∨ Q) (hIff : P ↔ Q)
variable (hAll : ∀ x, A x) (hEx : ∃ x, A x) (he : a = b)
```

Запись {lean}`‹Q›` ищет в контексте доказательство утверждения {lean}`Q`. Если поиск не удался, постройте его сами. Можно пока оставить пропуск `?_` или дать ему имя, например `?proveQ`.

::::class "tactic-cheatsheet"
:::table +colHeaders +stripedRows (cellGap := "0.12em 0.6em")
*
  * Утверждение
  * Построить доказательство
  * Если это гипотеза $`h`
*
  * {lean}`True`
  * {lean}`True.intro`
  * Можно пропустить
*
  * {lean}`False`
  * {lean}`‹¬ P› ‹P›` для некоторого {lean}`P`

    ```lean -show
    section
    variable (h : False)
    ```
  * {lean (type := "R")}`False.elim h`

    ```lean -show
    end
    ```
*
  * {lean}`P → Q`
  * {lean (type := "P → Q")}`fun hp => ‹Q›`

    ```lean -show
    section
    variable (h : P → Q)
    ```
  * {lean}`h ‹P›`

    ```lean -show
    end
    ```
*
  * {lean}`¬ P`
  * {lean (type := "¬ P")}`fun hp => ‹False›`

    ```lean -show
    section
    variable (h : ¬ P)
    ```
  * {lean}`h ‹P›`

    ```lean -show
    end
    ```
*
  * {lean}`P ∧ Q`
  * {lean (type := "P ∧ Q")}`⟨‹P›, ‹Q›⟩`

    ```lean -show
    section
    variable (h : P ∧ Q)
    ```
  * {lean}`h.left`, {lean}`h.right`

    ```lean -show
    end
    ```
*
  * {lean}`P ∨ Q`
  * {lean (type := "P ∨ Q")}`.inl ‹P›` или {lean (type := "P ∨ Q")}`.inr ‹Q›`

    ```lean -show
    section
    variable (h : P ∨ Q)
    ```
  * {lean (type := "R")}`h.elim (fun hp => ‹R›) (fun hq => ‹R›)`

    ```lean -show
    end
    ```
*
  * {lean}`P ↔ Q`
  * {lean (type := "P ↔ Q")}`⟨‹P → Q›, ‹Q → P›⟩`

    ```lean -show
    section
    variable (h : P ↔ Q)
    ```
  * {lean}`h.mp`, {lean}`h.mpr`

    ```lean -show
    end
    ```
*
  * {lean}`∀ x, A x`
  * {lean (type := "∀ x, A x")}`fun x =>/- !hide -/ have hx := hAll x; /- !end hide -/ ‹A x›`

    ```lean -show
    section
    variable (h : ∀ x, A x)
    ```
  * {lean}`h a`

    ```lean -show
    end
    ```
*
  * {lean}`∃ x, A x`
  * {lean (type := "∃ x, A x")}`⟨a, ‹A a›⟩`

    ```lean -show
    section
    variable (h : ∃ x, A x)
    ```
  * {lean (type := "R")}`h.elim (fun x hx => ‹R›)`

    ```lean -show
    end
    ```
*
  * {lean}`a = b`
  * {lean (type := "a = a")}`rfl`, если стороны равны по определению

    ```lean -show
    section
    variable (h : a = b)
    ```
  * {lean (type := "A b")}`h ▸ ‹A a›` имеет тип {lean}`A b`

    ```lean -show
    end
    ```
:::
::::

```lean -show
end
```

# Что почитать и попробовать

* [Theorem Proving in Lean 4, глава 3 «Propositions and Proofs»](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/) — доказательства как термы, импликация и гипотезы.
* [Глава 4 «Quantifiers and Equality»](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/) — всеобщность, существование и выбор свидетеля.
* [Глава 5 «Tactics»](https://lean-lang.org/theorem_proving_in_lean4/Tactics/) — построение доказательства по шагам и работа с подцелями.
* [Logic and Proof, главы 3–10](https://leanprover-community.github.io/logic_and_proof/) — логика высказываний и логика первого порядка. Обратите внимание на [главу 5 «Classical Reasoning»](https://leanprover-community.github.io/logic_and_proof/classical_reasoning.html) о доказательстве от противного.
* [Mathematics in Lean, глава 3 «Logic»](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html) — задачи об оценках функций. [Глава 4 «Sets and Functions»](https://leanprover-community.github.io/mathematics_in_lean/C04_Sets_and_Functions.html) — множества и функции.

```lean -show
section
set_option linter.unusedVariables false
variable (A B : Set ℝ) (x : ℝ)
```

Дополнительная задача: докажите {lean}`x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B` для двух множеств вещественных чисел. Раскройте определения принадлежности и пересечения.

```lean -show
end
```

```lean -show
end LectureTwoSlides
```
