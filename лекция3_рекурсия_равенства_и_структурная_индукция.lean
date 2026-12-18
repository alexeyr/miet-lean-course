import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Ring

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Рекурсия, равенства и структурная индукция" =>

# Рекурсия, равенства и структурная индукция

Программирование и доказательства на Lean 4

Лекция 3 · Алексей Романов

```lean -show
namespace LectureThreeSlides
```

# Из проверки на примерах — к закону для всех списков

В лекции 14 по Haskell мы проверяли, что отображение сохраняет конкатенацию. Что покажут две команды?

```lean -stretch
#eval ([1, 2] ++ [3]).map (· + 1)
#eval [1, 2].map (· + 1) ++ [3].map (· + 1)
```

:::fragment
В обоих случаях получаем {leanResult}`[2, 3, 4]`. Как перейти от одного вычисления к утверждению для любых списков и любой функции?
:::

# Как устроен список?

```lean -show
-- Для файла примеров
namespace ListDefinition
```

```lean -stretch
inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α
```

```lean -show
-- Для файла примеров
end ListDefinition
```

```lean -show
section
variable {α : Type} (x : α) (xs : List α)
```

:::fragment
Как и [`data`](https://www.haskell.org/onlinereport/haskell2010/haskellch4.html#x10-690004.2.1) в Haskell, {leanTactic}`inductive` задаёт [индуктивный тип](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/) через его конструкторы. Список рекурсивен, потому что хвост непустого списка сам является списком.

{lean}`α` — параметр типа {name}`List`: если голова имеет тип {lean}`α`, то хвост и весь список имеют один и тот же тип {lean}`List α`.

У стандартных списков {name List.nil}`[]` обозначает {name}`List.nil`, а {name List.cons}`x :: xs` — {name}`List.cons` с головой {lean}`x` и хвостом {lean}`xs`. Как записать {name «term[_]»}`[1, 2]` с их помощью?
:::

:::fragment
{lean}`1` {name List.cons}`::` {lean}`2` {name List.cons}`::` {name List.nil}`[]`. Тип элемента Lean восстанавливает из контекста.
:::

```lean -show
end
```

# Определяем отображение по конструкторам

```lean -stretch
def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  -- !fragment 0
  | x :: xs => f x :: mapL f xs
```

:::fragment (index := 0)
В каждом уравнении слева от стрелки стоит образец. Рекурсивный вызов получает хвост исходного списка. Почему вычисление дойдёт до пустого списка?
:::

:::fragment
Хвост — непосредственная часть непустого списка. Lean принимает такое определение как [структурную рекурсию](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/).
:::

:::fragment
Для неструктурных рекурсивных определений нужно обосновать завершение с помощью рекурсии по [фундированному отношению](https://en.wikipedia.org/wiki/Well-founded_relation) (well-founded recursion). Пример — алгоритм Евклида в конце лекции.

Можно также использовать `partial def`, чтобы явно допустить вычисления, которые могут не завершиться.
:::

# Какие равенства следуют из определения?

```lean -show
section
set_option linter.unusedVariables false
variable (f : Nat → Nat) (x : Nat)
```

Список {lean}`[x]` — это {lean}`x :: []`. Чему равен результат отображения для такого списка?

```lean -stretch
example (f : Nat → Nat) (x : Nat) :
    -- !fragment 0
    mapL f [x] = [f x] := by
  -- !fragment 1
  rfl
```

:::fragment (index := 1)
Тактика {leanTactic}`rfl` проверяет равенство с точностью до вычисления. Сначала получаем {lean}`f x :: mapL f []`, затем {lean}`f x :: []`. Для этого достаточно знать форму списка.
:::

```lean -show
end
```

# По какому аргументу вычисляется конкатенация?

```lean -show
section
set_option linter.unusedVariables false
variable {α β : Type} (f : α → β) (xs ys : List α)
variable (ih : mapL f (xs ++ ys) = mapL f xs ++ mapL f ys)
```

Для списков {lean}`xs ++ ys` означает {lean}`List.append xs ys`. Запишем конкатенацию по конструкторам:

```lean -stretch
def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys
```

:::fragment
Первый список определяет, какое уравнение применить. Что сможет вычислить Lean в выражении {lean}`xs ++ []`, пока конструктор {lean}`xs` неизвестен?
:::

:::fragment
Для произвольного {lean}`xs` вычисление останавливается. Равенство {lean}`xs ++ [] = xs` мы позже докажем индукцией.
:::

# Как выбрать переменную для индукции?

Докажем закон для любых типов элементов. Какой список нужно разобрать, чтобы вычисление {lean}`xs ++ ys` продвинулось?

```lean -stretch
theorem mapL_append {α β : Type}
    (f : α → β) (xs ys : List α) :
    mapL f (xs ++ ys) = mapL f xs ++ mapL f ys := by
  -- !fragment 0
  induction xs with
  | nil => rfl
  -- !fragment 1
  | cons x xs ih =>
    -- !fragment 2
    change f x :: mapL f (xs ++ ys) =
           f x :: (mapL f xs ++ mapL f ys)
    rw [ih]
```

:::fragment (index := 0)
{leanTactic}`induction` даёт по цели на каждый конструктор. В пустом случае обе стороны вычисляются в {lean}`mapL f ys`.
:::

:::fragment (index := 1)
{lean}`ih` (induction hypothesis) — имя гипотезы индукции. Для каждого рекурсивного аргумента конструктора можно считать, что для него утверждение уже доказано. У списка это хвост {lean}`xs`. У узла с двумя поддеревьями было бы две гипотезы.
:::

# Что именно утверждает гипотеза индукции?

В ветви `cons x xs ih` список {lean}`xs` — это хвост. После раскрытия определений цель имеет вид

{leanResult}`⊢ f x :: mapL f (xs ++ ys) = f x :: (mapL f xs ++ mapL f ys)`.

Каков тип гипотезы {lean}`ih` для хвоста? Какое подвыражение в левой части цели можно переписать с её помощью?

:::fragment
{leanResult}`ih : mapL f (xs ++ ys) = mapL f xs ++ mapL f ys`.

Заменяем {lean}`mapL f (xs ++ ys)` на {lean}`mapL f xs ++ mapL f ys`. Теперь обе стороны цели совпадают.
:::

# Сокращаем доказательство

```lean -stretch
example {α β : Type} (f : α → β) (xs ys : List α) :
    mapL f (xs ++ ys) = mapL f xs ++ mapL f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    -- !fragment
    simp [mapL, ih]
```

:::fragment
Тактика {leanTactic}`simp` раскрывает уравнения {name}`mapL`, упрощает конкатенацию и применяет гипотезу к хвосту. Почему мы выбрали для индукции первый список {lean}`xs`?
:::

:::fragment
Конкатенация {lean}`xs ++ ys` вычисляется по первому списку. В ветви {name List.cons}`cons` остаётся та же задача для его хвоста, а для хвоста уже есть гипотеза {lean}`ih`.
:::

# Попробуйте сами: пустой список справа

Для любого типа элементов докажите {lean}`xs ++ [] = xs`. Выберите переменную для индукции и назовите гипотезу для хвоста.

:::fragment
В непустом случае обе стороны начинаются с одного элемента. Запишите цель после раскрытия конкатенации. Как применить гипотезу под конструктором {name List.cons}`::`?
:::

# Проверяем решение

```lean -stretch
theorem appendNil {α : Type} (xs : List α) :
    xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  -- !fragment 0
  | cons x xs ih =>
    change x :: (xs ++ []) = x :: xs
    rw [ih]
```

:::fragment (index := 0)
Что изменится, если теперь сравнить сами функции «приписать пустой список» и «вернуть аргумент»?
:::

```lean -show
end
```

# Когда равны две функции?

```lean -show
section
set_option linter.unusedVariables false
variable {α : Type} (x : α) (xs : List α) (A B : Set α)
```

```lean -stretch
example {α : Type} :
    (fun xs : List α => xs ++ []) =
      (fun xs => xs) := by
  -- !fragment 0
  funext xs
  -- !fragment 1
  exact appendNil xs
```

:::fragment (index := 0)
Чтобы доказать равенство двух функций одного типа, достаточно доказать равенство их значений на произвольном аргументе. В {leanTactic}`funext xs` имя {lean}`xs` обозначает этот аргумент. Остаётся цель {leanResult}`⊢ xs ++ [] = xs`.
:::

:::fragment (index := 2)
Множество {lean}`Set α` задаётся предикатом принадлежности {lean}`α → Prop`. В доказательстве {name}`Set.ext` лемма {leanTactic}`funext` сводит равенство предикатов к равенству утверждений {lean}`x ∈ A` и {lean}`x ∈ B` для произвольного {lean}`x`. Затем по {name}`propext` достаточно доказать {lean}`x ∈ A ↔ x ∈ B`.
:::

```lean -show
end
```

# Как Lean выбирает правило экстенсиональности?

```lean -show
section
set_option linter.unusedVariables false
variable {α : Type} (xs : List α) (i : Nat) (a : α) (hi : i < xs.length)
```

```lean -stretch
example {α : Type} :
    (fun xs : List α => xs ++ []) =
      (fun xs => xs) := by
  ext xs : 1
  exact appendNil xs
```

У тактики {leanTactic}`ext` правило зависит от типа сравниваемых объектов. Ограничение `: 1` задаёт один шаг. Попробуйте убрать его в файле примеров: какое равенство тактика начнёт разбирать следующим?

:::fragment
После сравнения функций остаётся равенство списков. Для списков действует следующее правило экстенсиональности:
:::

:::fragment
Два списка равны, если для любого индекса {lean}`i` и значения {lean}`a` в одном списке на позиции {lean}`i` стоит {lean}`a` тогда и только тогда, когда в другом на той же позиции стоит {lean}`a`. Здесь остаётся цель {leanResult}`⊢ (xs ++ [])[i]? = some a ↔ xs[i]? = some a`.
:::

:::fragment
{lean}`xs[i]?` возвращает {lean}`some a`, если на позиции {lean}`i` стоит {lean}`a`, и {lean (type := "Option α")}`none`, если индекс вне списка. Запись {lean}`xs[i]` возвращает сам элемент и требует доказательства {lean}`i < xs.length`. Lean пытается найти его автоматически.
:::

```lean -show
end
```

# Как проверить индекс перед обращением к списку?

```lean -stretch
def indexStatus (xs : List Nat) (i : Nat) :
    String :=
  if i < xs.length then "в списке" else "вне списка"
```

[Условное выражение](https://lean-lang.org/doc/reference/latest/Terms/Conditionals/) выбирает одну из двух ветвей. Как вернуть сам элемент, если индекс допустим, и ноль в противном случае?

:::fragment
```lean -stretch
def getOrZero (xs : List Nat) (i : Nat) : Nat :=
  if h : i < xs.length then xs[i] else 0
```

```lean -show
section
set_option linter.unusedVariables false
variable (xs : List Nat) (i : Nat)
section
variable (h : i < xs.length)
```

В зависимом {name dite}`if` ветви получают доказательство. В первой ветви {lean}`h` имеет тип {lean}`i < xs.length`, и Lean использует его для проверки индекса в {lean}`xs[i]`.

```lean -show
end
variable (h : ¬ i < xs.length)
```

Во второй ветви {lean}`h` имеет тип {lean}`¬ i < xs.length`.

```lean -show
end
```
:::

# Как использовать равенство аргументов?

```lean -stretch
example (f : List Nat → Nat) (xs : List Nat) :
    f (xs ++ []) = f xs := by
  -- !fragment 0
  congr 1
  -- !fragment 1
  exact appendNil xs
```

:::fragment (index := 0)
Конгруэнтность означает, что функция переводит равные аргументы в равные значения. {leanTactic}`congr 1` снимает один уровень применения функции. Какое равенство осталось доказать?
:::

# Что изменится, если дважды добавить один индекс?

```lean -stretch
#eval [2, 2, 5].sum
#eval ∑ k ∈ {2, 2, 5}, k
```

:::fragment
{leanResult}`9` и {leanResult}`7`. В списке двойка встречается дважды. В конечном множестве каждый индекс участвует в сумме один раз.

```lean -show
section
set_option linter.unusedVariables false
variable {α : Type} (s : Finset α) (x : α)
```

Конечное множество {lean}`(s : Finset α)` можно использовать как {lean}`Set α`. Запись {lean}`x ∈ s` в обоих случаях означает одно и то же.

```lean -show
end
```
:::

```lean -show
section
set_option linter.unusedVariables false
variable (s : Finset Nat) (a : Nat) (f : Nat → Nat)
```

:::fragment
По {name}`Finset.sum_insert`, если {lean}`a ∉ s`, сумма по {lean}`insert a s` равна {lean}`f a + ∑ k ∈ s, f k`.
:::

:::fragment
Упражнение. Докажите {lean}`(∑ _k ∈ s, 1) = s.card` с помощью {name}`Finset.induction_on`. Начните с {lean (type := "Finset Nat")}`∅`. На шаге, зная утверждение для {lean}`s` и условие {lean}`a ∉ s`, докажите его для {lean}`insert a s`.
:::

```lean -show
end
```

```lean -show
-- Для файла примеров
-- Упражнение: докажите утверждение с помощью Finset.induction_on.
-- example (s : Finset Nat) : (∑ _k ∈ s, 1) = s.card := by
--   induction s using Finset.induction_on with
--   | empty => sorry
--   | insert a s ha ih => sorry
```

# Как свернуть конечное множество?

{name}`Finset.fold` применяет функцию к каждому элементу и объединяет результаты заданной операцией с начальным значением. У множества нет порядка обхода, поэтому операция должна быть {fragment (index := 0)}[ассоциативной и коммутативной.]

```lean -stretch
#eval Finset.fold max 0 id {2, 5, 3}
```

:::fragment
Получаем {leanResult}`5`. Для пустого множества останется начальное значение — здесь {lean}`0`.
:::

```lean -show
section
set_option linter.unusedVariables false
variable (s : Finset Nat) (f : Nat → Nat)
```

:::fragment
У суммы и произведения есть специальные обозначения:

* {lean}`∑ k ∈ s, f k` означает {lean}`s.sum f`. Для пустого множества сумма равна {lean}`0`.
* {lean}`∏ k ∈ s, f k` означает {lean}`s.prod f`. Для пустого множества произведение равно {lean}`1`.
:::

```lean -show
end
```

# Сумма по конечному множеству

```lean -show
section
set_option linter.unusedVariables false
variable (n : Nat) (u : Nat → ℝ)
```

{name}`Finset.range` сопоставляет числу {lean}`n` конечное множество всех натуральных чисел, строго меньших {lean}`n`. Например, {lean}`Finset.range 4` содержит 0, 1, 2 и 3.

```lean -stretch
#eval 4 ∈ Finset.range 4
#eval ∑ k ∈ Finset.range 4, k
```

:::fragment (index := 0)
{leanResult}`false` и {leanResult}`6`.

А чему равна сумма {lean}`∑ k ∈ Finset.range 0, k`? {fragment (index := 1)}[Пустая сумма равна {leanResult}`0`.]
:::

:::fragment (index := 2)
Какое слагаемое добавится при переходе от {lean}`n` к {lean}`n + 1`?
:::

# Отделяем последнее слагаемое

```lean -stretch
example (f : Nat → ℝ) (n : Nat) :
    (∑ k ∈ Finset.range (n + 1), f k) =
    (∑ k ∈ Finset.range n, f k) + f n :=
  -- !fragment
  Finset.sum_range_succ f n
```

Последний индекс равен {lean}`n`. В правой части остаётся сумма длины {lean}`n`. Именно о ней будет говорить гипотеза индукции.

# Почему в сумме разностей остаются только края?

Сложите три разности подряд: {lean}`(u 1 - u 0) + (u 2 - u 1) + (u 3 - u 2)`. Что останется после сокращения? Как записать ответ для суммы длины {lean}`n`?

:::fragment (index := 0)
```lean -stretch
example (u : Nat → ℝ) (n : Nat) :
    (∑ k ∈ Finset.range n, (u (k+1) - u k)) =
      u n - u 0 := by
  -- !fragment 1
  induction n with
  | zero => simp
  | succ n ih =>
    -- !fragment 2
    rw [Finset.sum_range_succ, ih]
    -- !fragment 3
    ring
```
:::

:::fragment (index := 2)
Щёлкните по {leanTactic}`rw [Finset.sum_range_succ, ih]`. Какая пара слагаемых уничтожается на последнем шаге?
:::

```lean -show
end
```

# Когда разные записи задают один и тот же объект?

[Фактор-тип](https://lean-lang.org/doc/reference/latest/The-Type-System/Quotients/) — это тип, элементы которого — классы эквивалентности. В Lean для его определения с помощью {name}`Quotient` нужно задать сетоид — тип с выделенным отношением эквивалентности.

Разобьём натуральные числа на классы по чётности. Положим `a ∼ b`, если остатки от деления на два совпадают. Сколько классов получится? В каком из них лежит 3?

:::fragment
Классов два. Числа 1 и 3 различны, но представляют один класс. Для построения фактор-типа Lean потребует доказать рефлексивность, симметричность и транзитивность отношения.
:::

# Задаём отношение эквивалентности

```lean -stretch
def parity : Setoid Nat where
  r a b := a % 2 = b % 2
  iseqv := ⟨fun _ => rfl,
            fun h => h.symm,
            fun h₁ h₂ => h₁.trans h₂⟩
```

Почему для доказательства всех трёх свойств достаточно свойств равенства?

:::fragment
Например, из равенств остатков для пар `a, b` и `b, c` транзитивность равенства даёт равенство остатков для `a, c`.
:::

# Переходим от представителей к классам

```lean -stretch
def parityClass (n : Nat) : Quotient parity :=
  Quotient.mk parity n

example : parityClass 1 = parityClass 3 := by
  -- !fragment 0
  apply Quotient.sound
  -- !fragment 1
  change 1 % 2 = 3 % 2
  rfl
```

:::fragment (index := 0)
{name}`Quotient.sound` переводит эквивалентность представителей в равенство классов. Какое вычисление осталось выполнить?
:::

# Как задать функцию на классах?

```lean -show
section
set_option linter.unusedVariables false
variable {α β : Type} (s : Setoid α) (a b : α) (f : α → β)
```

Пусть {lean}`f` задана на представителях. Чтобы получить функцию на {lean}`Quotient s`, нужно доказать: если {lean}`s.r a b`, то {lean}`f a = f b`. Тогда значение зависит только от класса.

```lean -stretch
def classRemainder : Quotient parity → Nat :=
  Quotient.lift (fun n : Nat => n % 2) (by
    -- !fragment 0
    intro a b hab
    exact hab)
```

:::fragment (index := 0)
По определению {name}`parity` гипотеза `hab` уже утверждает `a % 2 = b % 2`. А можно ли так же вернуть само число `n`?
:::

:::fragment (index := 1)
Нет: 1 и 3 представляют один класс. Для функции {lean (type := "Nat → Nat")}`fun n => n` пришлось бы доказать {lean}`1 = 3`.
:::

```lean -show
end
```

# Почему каждый класс равен классу нуля или единицы?

```lean -show
section
set_option linter.unusedVariables false
variable (n : Nat)
```

```lean -stretch
example (q : Quotient parity) :
    q = parityClass 0 ∨ q = parityClass 1 := by
  -- !fragment 0
  induction q using Quotient.ind with
  | _ n =>
    -- !fragment 1
    cases Nat.mod_two_eq_zero_or_one n with
    | inl h => exact Or.inl (Quotient.sound h)
    | inr h => exact Or.inr (Quotient.sound h)
```

:::fragment (index := 0)
По {name}`Quotient.ind` достаточно доказать утверждение для класса произвольного представителя {lean}`n`. Что мы знаем об остатке {lean}`n % 2`?
:::

:::fragment (index := 1)
Остаток равен 0 или 1. В первой ветви `h` означает, что {lean}`n` эквивалентно нулю. Лемма {name}`Quotient.sound` даёт равенство их классов. Во второй ветви получаем равенство с классом единицы.
:::

```lean -show
end
```

# Где фактор-типы встречаются в математике?

Для рациональных чисел можно взять пары целых с ненулевым знаменателем и отождествить пары с равными перекрёстными произведениями. Почему пары {lean (type := "Int × Int")}`(1, 2)` и {lean (type := "Int × Int")}`(2, 4)` задают одну дробь?

:::fragment
В Lean {lean}`ℚ` хранит сокращённую дробь с положительным знаменателем. Выбор канонического представителя даёт другую реализацию той же математической идеи.
:::

:::fragment
В основе {lean}`ℝ` в Mathlib лежит фактор-тип последовательностей Коши с рациональными членами. Последовательности эквивалентны, если их разность стремится к нулю.
:::

:::fragment
В основе {name}`Finset` тоже лежит фактор-тип: {name}`Multiset` отождествляет списки, отличающиеся лишь перестановкой элементов. Для конечного множества дополнительно требуется доказательство отсутствия повторений.
:::

# Почему завершается алгоритм Евклида?

```lean -show
section
set_option linter.unusedVariables false
variable (a b : Nat)
```

Чтобы найти НОД двух чисел, заменяем пару {lean}`(a, b)` на {lean}`(b, a % b)`, пока второй аргумент не станет нулём. Какое число уменьшается при каждом вызове?

```lean -stretch
def euclid (a b : Nat) : Nat :=
  match b with
  | 0 => a
  | k + 1 => euclid (k + 1) (a % (k + 1))
  -- !fragment 0
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.zero_lt_succ _)
```

:::fragment (index := 0)
В отличие от хвоста в {name}`mapL`, остаток вычисляется делением. Мера {lean}`b` строго убывает: по {name}`Nat.mod_lt` остаток меньше положительного делителя. Бесконечной убывающей цепочки натуральных чисел нет.
:::

:::fragment (index := 1)
```lean -stretch
#eval euclid 48 18
```
Второй аргумент принимает значения 18, 12, 6 и 0. Последний вызов возвращает 6.
:::

```lean -show
end
```

# Что почитать и попробовать

```lean -show
section
set_option linter.unusedVariables false
variable {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α)
```

* [Theorem Proving in Lean 4, глава 7 «Inductive Types»](https://lean-lang.org/theorem_proving_in_lean4/Inductive-Types/) — индуктивные типы, их конструкторы и принципы индукции.
* [Глава 8 «Induction and Recursion»](https://lean-lang.org/theorem_proving_in_lean4/Induction-and-Recursion/) — конструкторы, рекурсивные определения и индукция.
* [Mathematics in Lean, глава 5 «Elementary Number Theory»](https://leanprover-community.github.io/mathematics_in_lean/C05_Elementary_Number_Theory.html) — примеры индукции по натуральному числу.
* [Xena Project — What is a quotient?](https://xenaproject.wordpress.com/2025/02/09/what-is-a-quotient/) — аксиоматическое описание фактор-типов.

Дополнительная задача: докажите {lean}`mapL g (mapL f xs) = mapL (fun x => g (f x)) xs`. Сначала запишите гипотезу для хвоста, затем найдите её левую часть в цели.

```lean -show
end
```

```lean -show
end LectureThreeSlides
```
