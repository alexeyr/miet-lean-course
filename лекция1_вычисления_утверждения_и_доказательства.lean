import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Defs

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Вычисления, утверждения и доказательства" =>

# Вычисления, утверждения и доказательства

Программирование и доказательства на Lean 4

Лекция 1 · Алексей Романов

```lean -show
namespace LectureOneSlides
```

# Установка Lean в VS Code или VSCodium

```lean -show
-- Для файла примеров
-- Откройте папку курса в редакторе, затем этот файл.
```

1. Клонируйте [репозиторий курса](https://github.com/alexeyr/miet-lean-course) или скачайте архив через _Code → Download ZIP_ и распакуйте его.
1. Установите [VS Code](https://code.visualstudio.com/download) и [расширение Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4). Можно выбрать [VSCodium](https://vscodium.com/) и установить [то же расширение из Open VSX](https://open-vsx.org/extension/leanprover/lean4).
1. Через _File → Open Folder_ откройте папку с `lakefile.toml`, затем откройте `лекция1_примеры.lean`. Для установки Lean выберите в меню ∀ пункт _Documentation → Show Setup Guide_.
1. В терминале редактора выполните команду `lake exe cache get` с аргументами, указанными в начале `лекция1_примеры.lean`.

Пока идёт загрузка, можно работать в [Lean Playground](https://live.lean-lang.org/).
[Инструкция по установке](https://lean-lang.org/install/)

# Первые команды в Lean Playground

В [Lean Playground](https://live.lean-lang.org/) выберите среду с Mathlib и начните с `import Mathlib`. В файле курса `лекция1_примеры.lean` найдите комментарий «Слайд 3».

В редакторе поставьте курсор на команду. На слайде щёлкните по `#eval` или `+`, чтобы открыть панель Lean.

```lean -stretch
#eval 2 + 3 * 4
```

::::fragment
:::answerStep
{leanResult}`14`

Как изменится результат, если взять сумму в скобки?

```lean -stretch
#eval (2 + 3) * 4
```
:::
::::

::::fragment
:::answerStep
{leanResult}`20`

```lean -stretch
#check (2 + 3) * 4
```
:::
::::

::::fragment
:::answerStep
{leanResult}`(2 + 3) * 4 : ℕ`

При `import Mathlib` Lean выводит тип {lean}`Nat` как {lean}`ℕ`.

В редакторе наведите курсор на `+`, чтобы увидеть тип суммы и описание операции.
:::
::::

# Выражения, типы и универсумы


```lean -show
section
set_option linter.unusedVariables false
variable (T : Type) (e : T)
```

Запись `e : T` читается «выражение {lean}`e` имеет тип {lean}`T`». Например, {lean}`(2 : Nat)` обозначает число 2 типа {lean}`Nat`.

```lean -show
end
```


Типы тоже являются выражениями. Какой тип у самого {lean}`Nat`?

```lean -stretch
#check Nat
```

:::fragment
{leanResult}`Nat : Type`

```lean -stretch
#check Type
```
:::

:::fragment
{leanResult}`Type : Type 1`

*Универсум* — это тип, элементами которого являются типы. Например, {lean}`Nat` и {lean}`Int` принадлежат универсуму {lean}`Type`. Сам {lean}`Type` принадлежит следующему универсуму {lean}`Type 1`.

Все [универсумы](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/) по порядку — {lean}`Prop` (универсум утверждений), {lean}`Type` (он же {lean}`Type 0`), {lean}`Type 1`, {lean}`Type 2` и так далее.
:::

# Вычитание и типы операндов

Какой тип и какое значение получит каждое выражение?

```lean -show
-- Для файла примеров
#check (2 : Int) - 7
```

```lean -stretch
#eval (2 : Int) - 7
```

:::fragment
{leanResult}`-5 : Int`

Тип первого операнда задаёт тип второго: здесь {lean (type := "Int")}`7` имеет тип {lean}`Int`.

```lean -show
-- Для файла примеров
#check 2 - 7
```

```lean -stretch
#eval 2 - 7
```
:::

:::fragment
{leanResult}`0 : Nat`

Для записей вроде {lean}`2` и {lean}`7` Lean по умолчанию выбирает {lean}`Nat`, если их тип не задан контекстом. В натуральных числах вычитание ограничено снизу нулём.

Что произойдёт, если у операндов разные типы?

```lean -stretch
#eval (2 : Nat) - (7 : Int)
```
:::

:::fragment
{leanResult}`-5 : Int`
:::

# Приведение типов

Как Lean вычитает целое число из натурального?

```lean -stretch
#check (2 : Nat) - (7 : Int)
```

:::fragment
{leanResult}`↑2 - 7 : ℤ`

Знак `↑` показывает, где Lean вставил *приведение типов*: он преобразовал натуральное число {lean}`2` в целое. Вычитание даёт результат типа {lean}`Int`, который mathlib обозначает {lean}`ℤ`.

В выражении {lean}`(2 : Int) - 7` литерал {lean (type := "Int")}`7` сразу получает тип {lean}`Int` из контекста.

Наберите сокращение и нажмите пробел: {leanInput}`\N` для ℕ, {leanInput}`\Z` для ℤ, {leanInput}`\coe` для ↑.
Полный список в VS Code: `Ctrl+Shift+P` → _Show Unicode Input Abbreviations_. См. также [таблицу на GitHub](https://github.com/leanprover/vscode-lean4/blob/master/lean4-unicode-input/src/abbreviations.json).
:::

# Определение функции

```lean -stretch
def addOne (n : Nat) : Nat :=
  n + 1

#eval addOne 4
```

`def` вводит имя. В скобках стоят имя параметра и его тип. После скобок указан тип результата, после `:=` записано тело.

:::fragment
При вызове {lean}`addOne 4` параметр получает значение {lean}`4`, и команда выдаёт {leanResult}`5`.
:::

# Применение и скобки

```lean -stretch
def square (n : Nat) : Nat := n * n

#eval square 3 + 1
#eval square (3 + 1)
#eval square (square 3)
```

Применение функции связывает сильнее, чем сложение. Запись {lean}`square 3 + 1` означает {lean}`(square 3) + 1`.

:::fragment
Первое значение равно {leanResult}`10`.
:::

:::fragment
Во второй строке сначала вычисляется сумма, поэтому результат равен {leanResult}`16`.

Что нужно вычислить первым в последней строке? Каким будет окончательный ответ?
:::

:::fragment
Получим {leanResult}`9`, затем {leanResult}`81`.
:::

# Функция как аргумент

```lean -stretch
def twiceNat (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#check twiceNat addOne
#eval twiceNat addOne 3
```

Тип {lean}`Nat → Nat` описывает функцию с одним натуральным аргументом и натуральным результатом. Для ввода стрелки используйте {leanInput}`\to`.

:::fragment
После передачи {lean}`addOne` остаётся функция типа {leanResult}`Nat → Nat`.
:::

:::fragment
Применив её к {lean}`3`, получим {leanResult}`5`.
:::

# Функция без имени

```lean -stretch
#eval twiceNat (fun n => n * 2) 3
#eval twiceNat (fun n => n + n + 1) 3
```

В выражении {lean (type := "Nat → Nat")}`fun n => n * 2` слева от `=>` записан параметр, справа — результат. Тип параметра здесь известен из типа {lean}`twiceNat`.

:::fragment
В первом примере промежуточное значение равно {leanResult}`6`, окончательное — {leanResult}`12`. Найдите оба значения во втором примере.
:::

:::fragment
Получим {leanResult}`7`, затем {leanResult}`15`.
:::

:::fragment
Функцию {lean (type := "Nat → Nat")}`fun n => n + 1` можно записать короче: {lean (type := "Nat → Nat")}`(· + 1)`. Точка `·` обозначает место аргумента.

```lean -stretch
#eval twiceNat (· + 1) 3
```
:::

# Какой тип нужен для двукратного применения?

```lean -stretch
def twice {α : Type} (f : α → α) (x : α) : α :=
  f (f x)

#eval twice addOne 10
#eval twice (fun b => !b) true
```

`α : Type` — произвольный тип ({leanInput}`\alpha` для α). Тип `f : α → α` позволяет снова передать результат функции на вход.

Фигурные скобки объявляют неявный параметр.

:::fragment
В первом вызове Lean подставляет {lean}`Nat` и получает {leanResult}`12`.
:::

:::fragment
Во втором — {lean}`Bool` и получает {leanResult}`true`.
:::

:::fragment
Укажем тип по имени: 
```lean -stretch
#eval twice (α := Nat) addOne 10
```

{leanResult}`12`
:::

# Что именно проверяет Lean?

```lean -stretch
#eval twice addOne 3 = 5
```

* `#eval` проверяет равенство вычислением и выводит {leanResult}`true`.

:::fragment
```lean -stretch
#check twice addOne 3 = 5
```

* `#check` сообщает, что равенство имеет тип {lean}`Prop`. Тип {lean}`Prop` имеют и ложные утверждения.
:::

:::fragment
```lean -stretch
example                 : twice addOne 3 = 5 := by rfl
theorem twice_addOne_3  : twice addOne 3 = 5 := by rfl
```

* Обе записи требуют доказательства. `example` анонимен, а `theorem` даёт теореме имя. В следующих доказательствах можно сослаться на {lean}`twice_addOne_3`.
:::

```lean -show
-- Для файла примеров
example : twice addOne 3 = 5 := twice_addOne_3

-- Замените 5 на 6 в #check и в формулировке теоремы. Что примет Lean?
```

# Из чего состоит доказательство

```lean -stretch
example (n : Nat) : addOne n = n + 1 := by
  rfl
```


```lean -show
section
set_option linter.unusedVariables false
variable (n : Nat)
```

Параметр {lean}`n` произволен. За двоеточием после параметра стоит утверждение. Справа от `:=` нужно предъявить его доказательство.

```lean -show
end
```


`by` открывает блок тактик. Тактика `rfl` закрывает равенство, если обе стороны совпадают с точностью до вычисления. Здесь достаточно раскрыть определение {lean}`addOne`.

# Читаем цель в InfoView

```lean -show
-- Для файла примеров
-- Поставьте курсор перед sorry, чтобы увидеть цель, затем замените sorry на rfl.
```

```lean -stretch
example (n : Nat) : addOne n = n + 1 := by
  sorry
```

Поставьте курсор перед тактикой. Над знаком `⊢` видны данные и гипотезы, после него — цель.

```lean -show
section
set_option linter.unusedVariables false
variable (n : Nat)
```

{lean}`n` `:` {lean}`Nat`

`⊢` {lean}`addOne n = n + 1`

```lean -show
end
```

`sorry` оставляет пропуск в доказательстве. Lean принимает объявление с предупреждением `declaration uses 'sorry'` и продолжает проверять файл.

:::fragment
```lean -stretch
example (n : Nat) : addOne n = n + 1 := by
  rfl
```

Замените `sorry` на `rfl`. Раскрытие {lean}`addOne` доказывает равенство. После этого шага цель закрыта, а предупреждение исчезает.
:::

# От вычисления к общему утверждению

```lean -stretch
example {α : Type} (f : α → α) (x : α) :
    twice f x = f (f x) := by
  rfl
```


```lean -show
section
set_option linter.unusedVariables false
variable (α : Type) (f : α → α) (x : α)
```

Раскройте {name}`twice` в левой части. По обе стороны останется {lean}`f (f x)`, даже когда значения {lean}`f` и {lean}`x` неизвестны.

Как выбор {lean}`α` определяет типы {lean}`f` и {lean}`x`? Почему одно и то же доказательство `rfl` подходит для любых {lean}`α`, {lean}`f` и {lean}`x`?

```lean -show
end
```


# Разбираем неудачную попытку


```lean -show
section
set_option linter.unusedVariables false
variable (α : Type) (f : α → α) (x : α)
```

Замените правую часть предыдущего утверждения на {lean}`f x`. После раскрытия определения тактике пришлось бы доказать

```lean -show
end
```


```
⊢ f (f x) = f x
```

Проверьте кандидата в контрпримеры.

```lean -stretch
#eval twice addOne 3
#eval addOne 3
```

:::fragment
Первое вычисление даёт {leanResult}`5`.
:::

:::fragment
Второе даёт {leanResult}`4`. Здесь ошибка в самом утверждении. Верните исходную правую часть, прежде чем двигаться дальше.
:::

# Когда утверждение верно, а шаг не проходит

```lean -show
-- Для файла примеров
-- Раскомментируйте неудачную попытку и прочитайте сообщение Lean.
```

```lean +error -stretch
example (a b : Nat) : a + b = b + a := by
  rfl
```

:::fragment

```lean -show
section
set_option linter.unusedVariables false
variable (a b : Nat)
```

{leanTactic}`rfl` закрывает цель, когда обе стороны совпадают после вычисления. При произвольных {lean}`a` и {lean}`b` выражения {lean}`a + b` и {lean}`b + a` остаются разными.

```lean -show
end
```

:::

:::fragment
```lean -stretch
example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b
```


```lean -show
section
set_option linter.unusedVariables false
variable (a b : Nat)
```

Теорема о коммутативности даёт {lean}`Nat.add_comm a b` типа {lean}`a + b = b + a`. Тактика {leanTactic}`exact` закрывает цель этим доказательством.

```lean -show
end
```

:::

:::fragment
```lean -stretch
/- !hide -/ example (a b : Nat) : a + b = b + a := /- !end hide -/ by ac_rfl
```

Эту же цель закрывает {leanTactic}`ac_rfl`: при сравнении выражений тактика учитывает ассоциативность и коммутативность сложения.
:::

# Как переписать выражение с помощью rw?

```lean -stretch
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  rw [pow_two]
  rw [add_mul, mul_add, mul_add, mul_comm b a,
      pow_two, pow_two, two_mul, add_mul,
      ← add_assoc, add_assoc (a * a)]
```

```lean -stretch -panel -keep
theorem pow_two (x : ℝ) : x ^ 2 = x * x /- !hide -/ := _root_.pow_two x /- !end hide -/
```

Какую степень раскроет {name}`pow_two`? Щёлкните по первой тактике `rw`, чтобы увидеть цель после этой замены.

:::fragment

```
a b : ℝ
⊢ (a + b) * (a + b) = a ^ 2 + 2 * a * b + b ^ 2
```
:::

Дальше `rw` применяет равенства по порядку. Стрелка `←` меняет направление замены.

Какое переписывание превращает $`ba` в $`ab`?

# Как применить каждое правило столько раз, сколько нужно?

В предыдущем доказательстве {name}`pow_two` понадобилось трижды. Что получится, если раскрыть все квадраты и скобки по обе стороны равенства?

```lean -stretch
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  -- !fragment
  simp [pow_two, add_mul, mul_add, two_mul,
    mul_comm b a, add_assoc]
```

:::fragment
{leanTactic}`simp` применяет стандартные правила и леммы из списка в квадратных скобках. Запись `simp [*]` добавляет к ним все локальные гипотезы. С `only` стандартные правила отключаются. Ни одна из этих шести лемм не входит в стандартный набор.
:::

```lean -show
section
set_option linter.unusedVariables false
variable (a b : ℝ)
```

:::fragment
Общее правило {name}`mul_comm` подходит и к {lean}`a * a`: перестановка даёт то же {lean}`a * a`, поэтому {leanTactic}`simp` пропускает этот шаг. Здесь {lean}`mul_comm b a` заменяет {lean}`b * a` на {lean}`a * b`, а {name}`add_assoc` расставляет скобки вправо.
:::

```lean -show
end
```

# Как записать вычисление цепочкой равенств?

В {leanTactic}`calc` указываем промежуточные выражения. После `:=` доказываем один переход. Какой шаг раскрывает скобки?

```lean -stretch
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := calc
  (a + b)^2 = (a + b) * (a + b) := pow_two _
  -- !fragment
  _ = a*a + a*b + (b*a + b*b) := by
    rw [add_mul, mul_add, mul_add]
  -- !fragment
  _ = a^2 + 2*a*b + b^2 := by
    simp [pow_two, two_mul, add_mul,
      mul_comm b a, add_assoc]
```

:::fragment
В `pow_two _` Lean выводит аргумент `a + b` из доказываемого равенства. В `_ = …` слева стоит правая часть предыдущего равенства. Откуда берётся коэффициент 2?
:::

```lean -show
section
set_option linter.unusedVariables false
variable (a b c : ℝ)
```

:::fragment
В {leanTactic}`calc` можно использовать и другие транзитивные отношения. Например, из {lean}`a ≤ b` и {lean}`b < c` получаем {lean}`a < c`.
:::

```lean -show
end
```

# Как не перечислять все равенства?

```lean -stretch
example (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring
```

При раскрытии квадрата получаем $`a^2+ab+ba+b^2`.
Коммутативность даёт $`ba=ab`. Тактика {leanTactic}`ring` приводит обе стороны полиномиального равенства к общей нормальной форме и строит доказательство, которое проверяет ядро Lean.

:::fragment
Верна ли эта формула для матриц A и B типа {lean}`Matrix (Fin 2) (Fin 2) ℝ`?

{lean}`Fin 2` — тип с двумя значениями: 0 и 1. Первый {lean}`Fin 2` задаёт индексы строк, второй — столбцов. Получается вещественная матрица $`2\times2`.
:::

```lean -show
-- Для файла примеров
-- Верна ли эта формула для A B : Matrix (Fin 2) (Fin 2) ℝ?
-- Строки и столбцы индексируются значениями типа Fin 2: 0 и 1.
```

# Самостоятельно: два способа прибавить четыре

```lean -stretch
def addTwo (n : Nat) : Nat := n + 2
```


```lean -show
section
set_option linter.unusedVariables false
variable (n : Nat)
```

1. Вычислите {lean}`twice addTwo 5`. Сформулируйте, чему равно {lean}`twice addTwo n` для произвольного `n : Nat`, и докажите это с помощью `rfl`.
1. Для произвольного `x : ℝ` запишите равенство $`(x+2)+2=x+4` и выберите тактику. Объясните, откуда взялась четвёрка.

```lean -show
end
```


:::fragment
```lean -stretch
#eval twice addTwo 5
```

Результат — {leanResult}`9`.
:::

# Проверяем решения

```lean -stretch
example (n : Nat) :
    twice addTwo n = (n + 2) + 2 := by
  rfl

example (x : ℝ) : (x + 2) + 2 = x + 4 := by
  ring
```

В первом случае раскрываются два определения: {name}`twice` и {lean}`addTwo`. Во втором приводятся подобные слагаемые.

# От утверждения к доказательству

У каждого вещественного числа есть число больше него.

1. Какой тип в Lean имеет это утверждение?
1. Какие данные должен предоставить автор доказательства?

# Что почитать и где попрактиковаться


```lean -show
section
set_option linter.unusedVariables false
variable (α : Type)
```

* [Theorem Proving in Lean 4, глава 2 «Dependent Type Theory»](https://lean-lang.org/theorem_proving_in_lean4/Dependent-Type-Theory/). После лекции прочитайте разделы 2.1–2.4 о типах, функциях и вычислениях. Раздел 2.9 объясняет неявный аргумент {lean}`α` в нашем примере {name}`twice`.

```lean -show
end
```

* [Lean Game Server](https://adam.math.hhu.de/). Начните с _Natural Number Game_, чтобы потренироваться доказывать свойства натуральных чисел.
* [Learn Lean](https://lean-lang.org/learn/). Здесь собраны учебники по программированию на Lean и формализации математики.
* [Lean Community](https://leanprover-community.github.io/). Здесь можно найти документацию mathlib и задать вопрос в чате Zulip.

  * [Учебные материалы сообщества](https://leanprover-community.github.io/learn.html)

```lean -show
end LectureOneSlides
```

