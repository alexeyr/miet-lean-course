import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Предел суммы" =>

# Предел суммы

Программирование и доказательства на Lean 4

Лекция 5 · Алексей Романов

```lean -show
namespace LectureFiveSlides
```

# Что требуется от суммы?

```lean -show
-- Для файла примеров
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ i ≥ N, |u i - a| < ε
```

Как записать заключение теоремы о пределе суммы?

```lean -stretch
variable {u v : ℕ → ℝ} {a b : ℝ}

theorem seqAddDraft (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    -- !fragment 0
    SeqConverges (fun n => u n + v n) (a + b) :=
  by sorry
```

:::fragment (index := 0)
Как сократить запись, используя поточечное сложение функций?
:::

:::fragment (index := 1)
```lean -stretch
example (n : ℕ) : (u + v) n = u n + v n := rfl
```

Можно написать {lean}`SeqConverges (u + v) (a + b)`.
:::

# Достаточно ли одной точности?

Хотим, чтобы ошибка суммы по модулю была меньше $`0{,}1`. Для каждого слагаемого мы добились ошибки по модулю меньше $`0{,}1`. Достаточно ли этого?

:::fragment
Обе ошибки могут равняться $`0{,}08`. Тогда их сумма равна $`0{,}16`. Как изменить требования к слагаемым?
:::

:::fragment
Потребуем, чтобы каждая ошибка по модулю была меньше $`0{,}05`. Обязательно ли делить допуск поровну? {fragment}[Подойдут и $`0{,}03` с $`0{,}07`. Важно, чтобы их сумма не превышала $`0{,}1`.]
:::

# Два хвоста последовательностей

Пусть для выбранной точности первая оценка верна начиная с номера 12, вторая — с номера 7. Что мы знаем об ошибках при индексе 9? А при индексе 12?

:::fragment
При $`n=9` гарантирована только вторая оценка. При $`n=12` уже действуют обе. Какой порог выбрать в общем случае?
:::

:::fragment
```lean -stretch
#eval max 12 7
```

Подошла бы сумма порогов? {fragment}[Да. В определении сходимости нет требования найти наименьший порог.]
:::

# Разделим доказательство на две задачи

1. Для одного индекса оценить ошибку суммы через ошибки слагаемых. Какие свойства последовательностей здесь понадобятся? {fragment}[Никакие. Достаточно неравенства для четырёх вещественных чисел.]

:::fragment
2. Найти хвост, на котором обе ошибки достаточно малы. Какие свойства вещественных чисел здесь понадобятся? {fragment}[Можно рассуждать о любых двух свойствах натуральных чисел.]
:::

:::fragment
Сначала докажем обе леммы отдельно. Затем посмотрим, какие аргументы нужно передать каждой из них.
:::

# Откуда берётся ошибка суммы?

```lean -stretch
theorem sumError (x y a b : ℝ) :
    |(x + y) - (a + b)| ≤ /- !fragment 0 -/|x - a| + |y - b| := by/- !end fragment -/
  -- !fragment 1
  calc |(x + y) - (a + b)|
    _ = |(x - a) + (y - b)| := by
      congr
      ring
    -- !fragment 2
    _ ≤ |x - a| + |y - b| := abs_add_le _ _
```

Как записать ошибку суммы через ошибки слагаемых?

:::fragment (index := 1)
После {leanTactic}`congr` достаточно доказать равенство выражений под знаком модуля. С этим справляется {leanTactic}`ring`. Какое неравенство применим дальше?
:::

# Две строгие оценки

```lean -stretch
variable {x y ε : ℝ}

example (hx : |x - a| < ε / 2)
    (hy : |y - b| < ε / 2) :
    |x - a| + |y - b| < ε := by
  -- !fragment 0
  have h := add_lt_add hx hy
  -- !fragment 1
  simpa using h
```

:::fragment (index := 0)
Щёлкните по {leanTactic}`have h := add_lt_add hx hy` и посмотрите, что стоит справа от знака строгого неравенства. Как получить ровно {lean}`ε`?
:::

:::fragment (index := 1)
Тактика {leanTactic}`simpa using h` упрощает цель и тип гипотезы. Лемма {name}`add_halves` входит в стандартный набор правил и заменяет {lean}`ε / 2 + ε / 2` на {lean}`ε`.
:::

# Где возникает строгое неравенство?

```lean -stretch
theorem sumClose (hx : |x - a| < ε / 2)
    (hy : |y - b| < ε / 2) :
    |(x + y) - (a + b)| < ε := by
  calc
    |(x + y) - (a + b)|
        ≤ |x - a| + |y - b| := sumError x y a b
    -- !fragment 0
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    -- !fragment 1
    _ = ε := add_halves ε
```

Почему в первом шаге достаточно нестрогой оценки? {fragment}[Второй шаг строгий. Из $`A\le B` и $`B<C` следует $`A<C`.]

:::fragment
Потребовалась ли гипотеза {lean}`0 < ε`? На каком этапе она понадобится?
:::

# Как использовать максимум?

```lean -stretch
variable {M N i : ℕ}

example (hi : max M N ≤ i) : M ≤ i :=
  -- !fragment 0
  le_trans (le_max_left M N) hi
```

:::fragment (index := 0)
Как получить второе неравенство, заменив одну лемму?
:::

:::fragment (index := 1)
```lean -stretch
example (hi : max M N ≤ i) : N ≤ i :=
  le_trans (le_max_right M N) hi
```

Есть и лемма, которая даёт оба неравенства сразу. Какой у неё должен быть тип?
:::

# Максимум и конъюнкция

```lean -stretch
example : max M N ≤ i ↔ M ≤ i ∧ N ≤ i :=
  max_le_iff
```

В каком направлении нужно применить {name}`max_le_iff`, если известна оценка максимума?

:::fragment
```lean -stretch
example (hi : max M N ≤ i) : N ≤ i := by
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  exact hN
```

А как использовать обратное направление?
:::

:::fragment
```lean -stretch
example (hM : M ≤ i) (hN : N ≤ i) :
    max M N ≤ i :=
  max_le_iff.mpr ⟨hM, hN⟩
```
:::

# Свойство выполняется на хвосте

```lean -stretch
def OnTail (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, P i
```

Как записать, что с некоторого номера все индексы больше десяти?

:::fragment
```lean -stretch
example : OnTail (fun n => 10 < n) := by
  use 11
  intro n hn
  exact hn
```

Почему подходит {leanTactic}`exact hn`? Для натуральных чисел $`10<n` по определению означает $`11\le n`.
:::

:::fragment
В определении {name}`SeqConverges` какое свойство требуется на хвосте для заданной точности?
:::

# Где стоит квантор существования?

```lean -stretch
example : SeqConverges u a ↔
    ∀ ε : ℝ, 0 < ε →
      OnTail (fun n => |u n - a| < ε) :=
  Iff.rfl
```

Что изменится, если сначала выбрать порог и только потом потребовать оценку для всех положительных точностей?

:::fragment
Тогда с этого номера каждый член обязан равняться пределу. Если хотя бы один член хвоста отличается от предела, какую точность взять? {fragment}[Возьмём расстояние от этого члена до предела. Получим $`d<d` при $`d>0`.]
:::

# Пересечение двух хвостов

```lean -stretch
theorem OnTail.both {P Q : ℕ → Prop}
    (hp : OnTail P) (hq : OnTail Q) :
    OnTail (fun i => P i ∧ Q i) := by
  -- !fragment 0
  obtain ⟨M, hP⟩ := hp
  obtain ⟨N, hQ⟩ := hq
  -- !fragment 1
  use max M N
  intro i hi
  -- !fragment 2
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  exact ⟨hP i hM, hQ i hN⟩
```

:::fragment (index := 0)
После выбора двух порогов нужно предъявить один. Что будет известно об индексе после {leanTactic}`intro i hi`?
:::

# Переходим к следствию на том же хвосте

Если на хвосте выполняется свойство $`P` и для каждого индекса из $`P(n)` следует $`Q(n)`, то на хвосте выполняется и $`Q`. Нужно ли искать новый порог?

```lean -stretch
theorem OnTail.imp {P Q : ℕ → Prop}
    (hp : OnTail P) (h : ∀ i, P i → Q i) :
    OnTail Q := by
  -- !fragment 0
  obtain ⟨N, hN⟩ := hp
  use N
  intro i hi
  -- !fragment 1
  exact h i (hN i hi)
```

:::fragment (index := 1)
В нашей задаче $`P(n)` — пара оценок. Что будет играть роль $`Q(n)`?
:::

# Запрашиваем две оценки

```lean -stretch
example (hu : SeqConverges u a) (hε : 0 < ε) :
    OnTail (fun n => |u n - a| < ε / 2) := by
  -- !fragment 0
  have hhalf : 0 < ε / 2 := half_pos hε
  exact hu (ε / 2) hhalf
```

:::fragment (index := 0)
Именно здесь нужна положительность точности. Как получить оценку для второй последовательности?
:::

:::fragment (index := 1)
```lean -stretch
example (hv : SeqConverges v b) (hε : 0 < ε) :
    OnTail (fun n => |v n - b| < ε / 2) :=
  hv (ε / 2) (half_pos hε)
```
:::

# Собираем доказательство

```lean -stretch
theorem seqAdd (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (u + v) (a + b) := by
  intro ε hε
  -- !fragment 0
  have hhalf := half_pos hε
  have h := OnTail.both (ha (ε / 2) hhalf)
    (hb (ε / 2) hhalf)
  -- !fragment 1
  apply OnTail.imp h
  intro n hn
  -- !fragment 2
  exact sumClose hn.left hn.right
```

:::fragment (index := 0)
Щёлкните по строке с {name}`OnTail.both`. Какие два неравенства теперь выполняются на одном хвосте?
:::

# Доказательство прямо по определению

```lean -stretch
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun i => u i + v i) (a + b) := by
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨M, hu⟩ := ha (ε / 2) hhalf
  obtain ⟨N, hv⟩ := hb (ε / 2) hhalf
  -- !fragment 0
  use max M N
  intro i hi
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  -- !fragment 1
  exact sumClose (hu i hM) (hv i hN)
```

Какие строки выполняют работу {name}`OnTail.both`? Почему здесь не нужно явно строить конъюнкцию двух оценок?

# Как использовать доказанную теорему?

Из $`u_n\to a` и $`v_n\to b` выведите $`u_n+v_n+u_n\to a+b+a`. Сколько раз понадобится {name}`seqAdd`?

```lean -stretch
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n + v n + u n)
      (a + b + a) := by
  -- !fragment 0
  have hab := seqAdd ha hb
  -- !fragment 1
  exact seqAdd hab ha
```

:::fragment (index := 1)
Что произойдёт, если записать предел как $`2a+b`? Будет ли это равенство верно по определению?
:::

# Переписываем выражение для предела

```lean -stretch
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n + v n + u n)
      (2 * a + b) := by
  -- !fragment 0
  have he : 2 * a + b = a + b + a := by ring
  rw [he]
  -- !fragment 1
  exact seqAdd (seqAdd ha hb) ha
```

:::fragment (index := 0)
Здесь {leanTactic}`ring` доказывает равенство пределов. А если заменить и общий член на $`2u_n+v_n`, как доказать равенство двух последовательностей?
:::

:::fragment (index := 2)
```lean -stretch
example : (fun n => 2 * u n + v n) =
    (fun n => u n + v n + u n) := by
  funext n
  ring
```
:::

# От определения к библиотеке

```lean -stretch
open Filter Topology

theorem limitIff :
    Tendsto u atTop (𝓝 a) ↔ SeqConverges u a :=
  Metric.tendsto_atTop
```

В лекции 4 мы встретили запись {lean}`Tendsto u atTop (𝓝 a)`. Как перейти к ней от нашего определения?

:::fragment
```lean -stretch
example (ha : SeqConverges u a) :
    Tendsto u atTop (𝓝 a) :=
  limitIff.mpr ha
```

В каком направлении нужно применить {name}`limitIff`, чтобы вернуться к {lean}`SeqConverges u a`?
:::

# Предел суммы в mathlib

```lean -stretch
example (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n + v n) atTop
      (𝓝 (a + b)) :=
  -- !fragment 0
  ha.add hb
```

:::fragment (index := 0)
Щёлкните по имени теоремы {name}`Filter.Tendsto.add`. Найдите в её типе фильтр, общий для обеих гипотез. Почему он должен быть общим?
:::

:::fragment (index := 1)
Обе оценки должны выполняться одновременно. Для последовательностей пересечение двух хвостов снова содержит хвост. Для фильтра замкнутость относительно пересечения входит в определение.
:::

# Возвращаемся к исходной формулировке

```lean -stretch
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (u + v) (a + b) := by
  -- !fragment 0
  rw [← limitIff] at ha hb ⊢
  -- !fragment 1
  exact ha.add hb
```

:::fragment (index := 0)
В команде {leanTactic}`rw [← limitIff] at ha hb ⊢` указаны две гипотезы и цель. Посмотрите, как изменились все три утверждения.
:::

:::fragment (index := 1)
В каком из доказательств пришлось бы что-то менять, если бы вместо вещественных чисел мы складывали векторы?
:::

# Самостоятельно: предел разности

Как свести разность к сумме? Сначала докажите, что при смене знака последовательности знак предела тоже меняется.

```lean -stretch
theorem seqNeg (ha : SeqConverges u a) :
    SeqConverges (fun i => -u i) (-a) := by
  -- !fragment 0
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  use N
  intro i hi
  -- !fragment 1
  rw [neg_sub_neg, abs_sub_comm]
  exact hN i hi
```

:::fragment (index := 0)
Что получится после применения {name}`neg_sub_neg`? Как поменять местами числа под знаком модуля разности?
:::

# Проверяем решение

```lean -stretch
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n - v n) (a - b) :=
  -- !fragment 0
  seqAdd ha (seqNeg hb)
```

:::fragment (index := 0)
Почему не пришлось применять {name}`sub_eq_add_neg`? {fragment}[Для вещественных чисел вычитание по определению сводится к сложению с противоположным числом. Это верно и для общего члена, и для предела.]
:::

:::fragment (index := 2)
```lean -stretch
example (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n - v n) atTop
      (𝓝 (a - b)) :=
  ha.sub hb
```
:::

# Задачи на дом

1. Пусть $`u_n\to a` и $`v_n\to b`. Докажите, что $`2u_n-v_n\to 2a-b`, используя {name}`seqAdd` и {name}`seqNeg`. Сравните с доказательством через {name}`Filter.Tendsto.add` и {name}`Filter.Tendsto.sub`.

2. Докажите, что изменение конечного числа членов не меняет предела. Сформулируйте условие совпадения двух последовательностей с некоторого номера через {name}`OnTail`. Как объединить его с оценкой для заданной точности?

3. Пусть $`u_n\to a` и $`v_n\to b`. Докажите по определению, что $`u_n v_n\to ab`. Используйте равенство $`u_n v_n-ab=u_n(v_n-b)+b(u_n-a)`.

```lean -show
-- Для файла примеров
-- 1. Предел линейной комбинации
-- example (ha : SeqConverges u a) (hb : SeqConverges v b) :
--     SeqConverges (fun n => 2 * u n - v n) (2 * a - b) := by
--   sorry

-- 2. Совпадение на хвосте
-- example (ha : SeqConverges u a) (h : OnTail (fun n => u n = v n)) :
--     SeqConverges v a := by
--   sorry

-- 3. Предел произведения по определению
-- example (ha : SeqConverges u a) (hb : SeqConverges v b) :
--     SeqConverges (fun n => u n * v n) (a * b) := by
--   sorry
```

# Что почитать

* [Mathematics in Lean, глава 3 «Logic», раздел 3.6 «Sequences and Convergence»](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html#sequences-and-convergence). Сравните доказательство предела суммы с нашим доказательством по определению.
* [Mathematics in Lean, глава 11 «Topology», раздел 11.1 «Filters»](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html#filters). Как говорить о свойствах, которые выполняются начиная с некоторого момента.
* [Mathlib Phrasebook, глава 8 «Filters»](https://leanprover-community.github.io/mathlib-phrasebook/Filters/). Как записывать пределы с помощью {name}`Filter.Tendsto`.

```lean -show
end LectureFiveSlides
```
