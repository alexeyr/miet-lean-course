import CourseSlides
import Mathlib.Basic.Real.Basic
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

theorem course_add_comm : x + y = y + x := add_comm x y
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
variable (P Q : Prop)
```

Чтобы доказать [импликацию](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/) {lean}`P → Q`, предположим {lean}`P` и докажем {lean}`Q`. Тактика {leanTactic}`intro hp` даёт гипотезе имя `hp` и оставляет заключение импликации новой целью.

```lean -show
end
```

```lean -stretch
example (P : Prop) : P → P := by
  -- !fragment 0
  intro hp
  -- !fragment 2
  exact hp
```

До первого шага цель — `⊢ P → P`. Что покажет InfoView после {leanTactic}`intro hp`?

:::fragment (index := 1)
```
P : Prop
hp : P
⊢ P
```
:::

:::fragment (index := 2)
Цель уже доказана гипотезой `hp`. Команда {leanTactic}`exact hp` предъявляет это доказательство и закрывает цель.
:::

# Конъюнкция: какие доказательства нужны для «и»?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (h : P ∧ Q)
```

Чтобы доказать [конъюнкцию](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#And___intro) {lean}`P ∧ Q`, нужны доказательства обоих утверждений. Если дана гипотеза {lean}`h` : {lean}`P ∧ Q`, то {lean}`h.left` доказывает {lean}`P`, а {lean}`h.right` доказывает {lean}`Q`.

Как собрать из них доказательство {lean}`Q ∧ P`?

```lean -stretch
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  -- !fragment
  And.intro h.right h.left
```

:::fragment
Краткая запись — {lean (type := "Q ∧ P")}`⟨h.right, h.left⟩`. По ожидаемому типу {lean}`Q ∧ P` Lean выбирает конструктор {name}`And.intro`. Для ввода `∧` используйте {leanInput}`\and`.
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

```lean -show
end
```

```lean -stretch
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  -- !fragment
  cases h with
  | inl hp => exact Or.inr hp
  -- !fragment
  | inr hq => exact Or.inl hq
```

:::fragment
`cases` разбирает оба случая. В первой ветви есть доказательство `P`. Почему для цели `Q ∨ P` нужен именно {name}`Or.inr`? Для ввода [дизъюнкции](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Or___inl) `∨` используйте {leanInput}`\or`.
:::

# Отрицание: как доказать «ни P, ни Q»?

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q)
```

[Отрицание](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Not) {lean}`¬ P` означает {lean}`P → False`. Доказательство отрицания принимает доказательство {lean}`P` и выводит противоречие. Для ввода `¬` используйте {leanInput}`\not`.

Пусть {lean}`hnp` : {lean}`¬ P` и {lean}`hnq` : {lean}`¬ Q`. Как доказать {lean}`¬ (P ∨ Q)`? Какой будет цель после {leanTactic}`intro h`?

```lean -show
end
```

:::fragment
{leanResult}`h : P ∨ Q` и {leanResult}`⊢ False`. Разберите `h` по случаям. Какую гипотезу можно применить в каждой ветви?
:::

:::fragment
```lean -stretch
example (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q) : ¬ (P ∨ Q) := by
  intro h
  cases h with
  | inl hp => exact hnp hp
  | inr hq => exact hnq hq
```
:::

# Равносильность: что нужно доказать в обе стороны?

`P ↔ Q` означает, что из `P` следует `Q` и из `Q` следует `P`. Возьмём пример: почему `P ∧ P` равносильно `P`? Какое направление использует проекцию, а какое — конструктор?

```lean -stretch
theorem andSelf (P : Prop) : (P ∧ P) ↔ P := by
  -- !fragment
  constructor
  -- !fragment
  · intro h
    exact h.left
  -- !fragment
  · intro hp
    exact And.intro hp hp
```

:::fragment
У доказанной [равносильности](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Iff___intro) поле `.mp` даёт прямую импликацию, а `.mpr` — обратную. Для ввода `↔` используйте {leanInput}`\iff`.
:::

# Что значит «для каждого»?

В конце первой лекции мы спросили, каков тип утверждения «у каждого вещественного числа есть число больше него».

```lean -stretch
#check ∀ x : ℝ, ∃ y : ℝ, x < y
```

:::fragment
Тип утверждения — {leanResult}`Prop`. Квантор `∀` вводит произвольный аргумент, а `∃` требует предъявить значение и доказать его свойство.
:::

```lean -show
section
set_option linter.unusedVariables false
variable (x y : ℝ)
```

:::fragment
Для `∀` введите {leanInput}`\forall` или короче {leanInput}`\all`, для `∃` — {leanInput}`\exists` или {leanInput}`\ex`. Какое значение {lean}`y` вы выберете, когда стало известно {lean}`x`?
:::

```lean -show
end
```

# Предъявляем свидетеля

```lean -stretch
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  refine ⟨x + 1, ?_⟩
  exact lt_add_of_pos_right x zero_lt_one
```

```lean -show
section
set_option linter.unusedVariables false
variable (x : ℝ)
```

:::fragment
После `intro x` в контексте есть {lean}`x` : {lean}`ℝ`. Выбранное значение {lean}`x + 1` называется *свидетелем* существования. Какую цель оставляет `?_`?
:::

:::fragment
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

:::fragment
Сначала выбираем одно число {lean}`M`. Какое бы {lean}`x` нам затем ни дали, значение {lean}`f x` должно быть не больше этого числа.
:::

:::fragment
Какую границу можно взять для постоянной функции со значением 3? Обязана ли граница быть наименьшей?
:::

```lean -show
end
```

# Доказываем ограниченность константы

```lean -stretch
theorem constBound (c : ℝ) : BoundedAbove (fun _ => c) := by
  refine ⟨c, ?_⟩
  intro x
  exact le_rfl
```

```lean -show
section
set_option linter.unusedVariables false
variable (c x : ℝ)
```

:::fragment
Lean раскрывает {lean}`BoundedAbove`. После выбора {lean}`c` цель — доказать неравенство для каждого {lean}`x`. Применение постоянной функции сводится к {lean}`c`, и остаётся {lean}`c ≤ c`.
:::

:::fragment
При {lean}`c = 3` подойдёт и граница 4. Определение требует только верхней оценки.
:::

```lean -show
end
```

# Что изменится, если переставить кванторы?

```lean -stretch
example (f : ℝ → ℝ) : ∀ x : ℝ, ∃ M : ℝ, f x ≤ M := by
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

# Как применить оценку в конкретной точке?

```lean -show
-- Для файла примеров
section
```

```lean -stretch
variable (f : ℝ → ℝ)

example (M : ℝ) (hM : ∀ x, f x ≤ M) : f 2 ≤ M := by
  -- !fragment
  exact hM 2
```

```lean -show
section
set_option linter.unusedVariables false
variable (P Q : Prop) (hp : P) (h : P → Q) (M : ℝ) (hM : ∀ x, f x ≤ M)
```

:::fragment
*Устранение `∀`.* Применяем {lean}`hM` к числу 2 и получаем {lean}`hM 2` типа {lean}`f 2 ≤ M`. Сравните с {lean}`h hp` для импликации.
:::

:::fragment
Какое доказательство даст {lean}`hM (M + 1)`? Сначала выпишите его тип, затем замените точку 2 в примере.
:::

```lean -show
end
```

# Как разобрать гипотезу существования?

```lean -stretch
example (hf : BoundedAbove f) : ∃ M : ℝ, f 0 ≤ M := by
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
*Устранение `∃`.* Команда `obtain` даёт локальные имена свидетелю {lean}`M` и доказательству его свойства {lean}`hM` : {lean}`∀ x, f x ≤ M`. С ними продолжаем доказывать исходную цель.
:::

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
example (hf : BoundedAbove f) : ∃ M : ℝ, f 0 ≤ M :=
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

[Тактика](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Tauto.html#Mathlib.Tactic.Tauto.tauto) умеет и разбирать гипотезу с `∃`, и строить доказательство цели с `∃`. Какой свидетель из гипотезы подойдёт для цели?

```lean -stretch
example (P Q : ℝ → Prop) (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  -- !fragment
  tauto
```

# Множество всех верхних границ

```lean -stretch
def upperBoundsOf (u : ℝ → ℝ) : Set ℝ :=
  {M | ∀ x, u x ≤ M}

example : BoundedAbove f ↔ (upperBoundsOf f).Nonempty := Iff.rfl
```

В Lean {lean}`Set ℝ` — предикат {lean}`ℝ → Prop`. Условие после вертикальной черты определяет принадлежность множеству.

:::fragment
Прочитайте {lean}`3 ∈ upperBoundsOf f`. Как опровергнуть это утверждение, сделав одно измерение?
:::

```lean -show
section
set_option linter.unusedVariables false
variable (x : ℝ)
```

:::fragment
Достаточно найти {lean}`x`, для которого {lean}`3 < f x`. Знак `↔` в примере означает [равносильность](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Logical-Connectives/#Iff___intro). После раскрытия определений с обеих сторон записано одно условие.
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
{lean}`M` — произвольная граница функции {lean}`g`. Гипотеза {lean}`hM` даёт {lean}`g x ≤ M`. Из {lean}`f x ≤ g x` и {lean}`g x ≤ M` следует {lean}`f x ≤ M`, поэтому граница подходит для {lean}`f`.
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
theorem sumBound (hf : BoundedAbove f) (hg : BoundedAbove g) :
    BoundedAbove (fun x => f x + g x) := by
  -- !fragment
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  -- !fragment
  refine ⟨M + N, ?_⟩
  intro x
  -- !fragment
  have hx : f x ≤ M := hM x
  exact add_le_add hx (hN x)
```

:::fragment
Щёлкните по `intro x` и прочитайте цель. После `have` в контексте появится имя для оценки в этой точке. Какой тип имеет второй аргумент {name}`add_le_add`?
:::

# Что если функция не ограничена?

```lean -show
section
set_option linter.unusedVariables false
variable (M : ℝ)
```

Предположим, что у тождественной функции есть верхняя граница {lean}`M`. В какой точке значение функции окажется больше этой границы?

```lean -show
end
```

:::fragment
```lean -stretch
example : ¬ BoundedAbove (fun x : ℝ => x) := by
  intro h
  obtain ⟨M, hM⟩ := h
  have hle : M + 1 ≤ M := hM (M + 1)
  have hlt : M < M + 1 := lt_add_of_pos_right M zero_lt_one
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
  refine ⟨M + c, ?_⟩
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

# Что почитать и попробовать

* [Theorem Proving in Lean 4, глава 3](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/) — доказательства как термы, импликация и гипотезы.
* [Глава 4 той же книги](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/) — всеобщность, существование и выбор свидетеля.
* [Mathematics in Lean, раздел о логике](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html) — задачи об оценках функций.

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
