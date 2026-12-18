import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Алгебраические структуры и предел последовательности" =>

# Алгебраические структуры и предел последовательности

Программирование и доказательства на Lean 4

Лекция 4 · Алексей Романов

```lean -show
namespace LectureFourSlides
```

# От квадрата суммы к произвольной степени

В первой лекции мы раскрывали квадрат суммы. Как записать ту же формулу для произвольного натурального показателя?

```lean -show
section
set_option linter.unusedVariables false
variable (n k : ℕ)
```

:::fragment (index := 0)
```lean -stretch
example (a b : ℝ) (n : ℕ) :
    (a + b)^n = ∑ k ∈ Finset.range (n + 1),
      n.choose k * a^k * b^(n-k) := by
  -- !fragment 1
  rw [add_pow]
  -- !fragment 2
  ac_rfl
```

{lean}`n.choose k` — биномиальный коэффициент $`C_n^k`. В этом произведении Lean сам приводит его из {lean}`ℕ` в {lean}`ℝ`.

Почему в {name}`Finset.range` передаём число на единицу больше показателя? {fragment (index := 1)}[Индекс пробегает значения от нуля до показателя включительно.]
:::

:::fragment (index := 1)
У {name}`add_pow` коэффициент стоит последним. Как поставить его первым? {fragment (index := 2)}[{leanTactic}`ac_rfl` проверяет равенство с точностью до ассоциативности и коммутативности. Здесь достаточно переставить множители и изменить расстановку скобок.]
:::

```lean -show
end
```

# Выпишем сумму для квадрата

```lean -stretch
#eval List.range 3
#eval [0, 1, 2].map (Nat.choose 2 ·)
```

:::fragment
Индексы — 0, 1, 2. Коэффициенты — 1, 2, 1. Как выглядят три слагаемых в порядке возрастания индекса?
:::

:::fragment
```lean -stretch
example (a b : ℝ) :
    (a + b)^2 = b^2 + 2*a*b + a^2 := by ring
```

При $`k=0` из обеих скобок выбираем $`b` и получаем $`b^2`. При $`k=1` из одной скобки выбираем $`a`, из другой — $`b`. Два варианта дают $`ab+ba=2ab`. При $`k=2` из обеих скобок выбираем $`a` и получаем $`a^2`.
:::

# На каком шаге нужна коммутативность?

```lean -stretch
example {R : Type} [Ring R] (a b : R) :
    (a + b)^2 = (a*a + a*b) + (b*a + b*b) := by
  -- !fragment 0
  rw [pow_two, add_mul, mul_add, mul_add]
```

```lean -show
section
variable (R : Type)
```

Квадратные скобки обозначают параметр-экземпляр. Здесь {lean}`Ring R` задаёт операции и законы кольца на {lean}`R`. При выборе конкретного типа Lean сам ищет подходящий [экземпляр класса](https://lean-lang.org/doc/reference/latest/Type-Classes/).

```lean -show
end
```

:::fragment (index := 0)
Для квадратных матриц это разложение тоже верно. Можно ли собрать два средних слагаемых?
:::

:::fragment
Их можно заменить удвоенным произведением, если эти два элемента коммутируют. У произвольных матриц порядок множителей важен.
:::

# Одно доказательство для разных колец

```lean -stretch
example {R : Type} [CommRing R] (a b : R) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  -- !fragment 0
  ring
```

:::fragment (index := 0)
Класс {name}`CommRing` дополнительно требует коммутативности умножения. Теперь тактика {leanTactic}`ring` может собрать два смешанных слагаемых.
:::

:::fragment
```lean -stretch
#synth CommRing ℤ
#synth CommRing ℝ
```

Обе команды показывают, какой экземпляр нашёл Lean.
:::

# Как объявить класс с законом?

```lean -stretch
class Involution (α : Type) where
  act : α → α
  act_act (x : α) : act (act x) = x
```

Инволюция — операция, которая при повторном применении возвращает исходное значение. Какую инволюцию на целых числах вы знаете?

:::fragment (index := 0)
```lean -stretch
instance : Involution ℤ where
  act x := -x
  act_act x := neg_neg x
```

Экземпляр задаёт операцию и доказывает закон с помощью {name}`neg_neg`.
:::

:::fragment (index := 1)
```lean -stretch
#synth Involution ℤ
#eval Involution.act (7 : ℤ)
```

Объявление экземпляра регистрирует его для поиска. Поэтому {lean}`Involution.act (7 : ℤ)` вычисляется в {leanResult}`-7`.
:::

# Как задать инволюцию для любого кольца?

В любом кольце есть противоположный элемент, а лемма {name}`neg_neg` даёт нужный закон. Как обобщить экземпляр для целых чисел?

:::fragment (index := 0)
```lean -stretch
instance ringInvolution {R : Type} [Ring R] :
    Involution R where
  act x := -x
  act_act x := neg_neg x
```
:::

:::fragment (index := 1)
```lean -stretch
#synth Involution ℝ
example (x : ℝ) : Involution.act x = -x := rfl
```

Чтобы получить {lean}`Involution ℝ`, Lean находит {lean}`Ring ℝ` и применяет {name}`ringInvolution`.
:::

:::fragment (index := 2)
Какие свойства кольца мы использовали? Можно ли ослабить требование к типу? {fragment (index := 3)}[Для ответа на этот вопрос посмотрите на тип {name}`neg_neg`.]
:::

# Как велика суммарная ошибка?

Два слагаемых изменились на $`x` и $`y`. Если одна ошибка равна 3, а другая равна −2, чему равен модуль суммарной ошибки? {fragment (index := 0)}[Он равен 1.]

:::fragment (index := 0)
Если обе ошибки положительны и равны 3 и 2, получится 5.

Какую верхнюю оценку можно дать, зная только модули ошибок? {fragment (index := 1)}[$`|x+y|\le |x|+|y|`. Это неравенство треугольника.]
:::

:::fragment (index := 1)
Как его доказать? {fragment (index := 2)}[Сложим оценки для отдельных слагаемых.]
:::

# Что означает верхняя граница для модуля?

```lean -stretch
example (t M : ℝ) : |t| ≤ M ↔ t ≤ M ∧ -t ≤ M :=
  abs_le'
```

Чтобы ограничить модуль суммы, какие два выражения нужно оценить сверху?

:::fragment
Саму сумму и противоположное ей число. Леммы {name}`le_abs_self` и {name}`neg_le_abs` дают обе оценки для каждого слагаемого.
:::

# Доказываем неравенство треугольника

```lean -stretch
theorem triangle (x y : ℝ) : |x+y| ≤ |x| + |y| := by
  apply abs_le'.mpr
  constructor
  -- !fragment 0
  · exact add_le_add (le_abs_self x) (le_abs_self y)
  -- !fragment 1
  · simpa only [neg_add] using
      add_le_add (neg_le_abs x) (neg_le_abs y)
```

:::fragment (index := 0)
Первая ветвь складывает две верхние оценки. Как привести вторую цель к такому же виду?
:::

:::fragment (index := 1)
Лемма {name}`neg_add` раскрывает минус перед суммой. Готовая лемма — {name}`abs_add_le`.
:::

:::fragment (index := 2)
Ту же ветвь можно записать в два шага:

```lean -stretch
example (x y : ℝ) : -(x+y) ≤ |x|+|y| := by
  simp only [neg_add]
  exact add_le_add (neg_le_abs x) (neg_le_abs y)
```

{leanTactic}`simp` упрощает цель. В записи с {leanTactic}`simpa` мы указываем готовое доказательство: Lean упрощает и его тип, и цель, затем проверяет, совпали ли они.
:::

# Две ошибки в одной оценке

Если вместо $`a` и $`b` взять приближения $`x` и $`y`, то ошибка суммы равна $`(x+y)-(a+b)`. Как выделить ошибки отдельных слагаемых?

:::fragment (index := 0)
```lean -stretch
example (x y a b : ℝ) :
    |(x+y)-(a+b)| ≤ |x-a| + |y-b| := by
  have h : (x+y)-(a+b) = (x-a)+(y-b) := by ring
  -- !fragment 1
  rw [h]
  exact abs_add_le _ _
```
:::

:::fragment (index := 1)
Позже вместо двух приближений возьмём члены двух последовательностей с одним и тем же номером. Полученная оценка понадобится для предела суммы.
:::

# Самостоятельно: через промежуточную точку

На прямой отметили точки $`x`, $`y` и $`z`. Докажите, что расстояние от $`x` до $`y` не превосходит длины пути через $`z`. К каким выражениям применить неравенство треугольника?

:::fragment (index := 0)
```lean -stretch
example (x y z : ℝ) : |x-y| ≤ |x-z| + |z-y| := by
  calc
    |x-y| = |(x-z)+(z-y)| := by
      rw [sub_add_sub_cancel]
    -- !fragment 1
    _ ≤ _ := abs_add_le _ _
```
:::

# С какого номера достаточно близко?

Теперь оценим расстояние от члена последовательности до её предела. Члены последовательности $`u_n = 1/(n+1)` приближаются к нулю. Нумерацию начинаем с нуля. С какого номера расстояние до нуля строго меньше $`1/4`?

:::fragment
Подходит номер 4: при $`n=3` расстояние ещё равно $`1/4`, а при $`n\geq 4` оно не больше $`1/5`. Подойдёт ли номер 10? {fragment}[Да. Нам нужен любой подходящий порог.]
:::

:::fragment
Если потребовать расстояние меньше $`1/100`, номер 4 уже не подойдёт. Что выбирается раньше: точность или порог?
:::

# Записываем определение

```lean -stretch
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ n ≥ N, |u n - a| < ε
```

```lean -show
section
set_option linter.unusedVariables false
variable (u : ℕ → ℝ) (a ε : ℝ) (N n : ℕ)
```

Последовательность {lean}`u` сходится к {lean}`a`, если для каждой положительной точности {lean}`ε` найдётся порог {lean}`N`, начиная с которого *все* члены отличаются от предела меньше чем на {lean}`ε`.

:::fragment
{lean}`∀ n ≥ N, |u n - a| < ε` сокращает запись {lean}`∀ n : ℕ, N ≤ n → |u n - a| < ε`. Изменится ли понятие сходимости, если заменить {lean}`n ≥ N` на {lean}`n > N`? {fragment}[Нет. Для строгого неравенства подходит тот же порог. При переходе от строгого к нестрогому достаточно взять порог {lean}`N + 1`.]
:::

```lean -show
end
```

# Переводим расстояние в принадлежность

Пусть точность положительна. На прямой отмечен один член последовательности. Как записать, что он попал внутрь интервала?

```html
<svg viewBox="0 0 920 110" style="width:82%;height:125px" role="img" aria-label="Открытый интервал от a минус ε до a плюс ε; точка uₙ лежит между a и правой границей"><path d="M45 42H885m-12 -7 12 7 -12 7" fill="none" stroke="#f8f8f2" stroke-width="2"/><path d="M188 42H732" stroke="#8be9fd" stroke-width="7"/><g fill="#282a36" stroke="#8be9fd" stroke-width="4"><circle cx="188" cy="42" r="8"/><circle cx="732" cy="42" r="8"/></g><path d="M460 32v20" stroke="#f8f8f2" stroke-width="2"/><circle cx="570" cy="42" r="7" fill="#ffb86c"/><g fill="#f8f8f2" font-size="26" text-anchor="middle"><text x="188" y="88">a − ε</text><text x="460" y="88">a</text><text x="570" y="88" fill="#ffb86c">uₙ</text><text x="732" y="88">a + ε</text></g></svg>
```

:::fragment
```lean -stretch
example (x a ε : ℝ) :
    |x - a| < ε ↔
      x ∈ Set.Ioo (a - ε) (a + ε) :=
  calc
    |x - a| < ε ↔ x ∈ Metric.ball a ε := Iff.rfl
    _ ↔ x ∈ Set.Ioo (a - ε) (a + ε) := by
      rw [Real.ball_eq_Ioo]
```

Открытый шар на вещественной прямой — открытый интервал. Это и утверждает {name}`Real.ball_eq_Ioo`.
:::

# Один член или весь хвост?

```lean -show
section
set_option linter.unusedVariables false
variable (ε : ℝ) (N n : ℕ)
```

Для заданной {lean}`ε` требуется найти {lean}`N`, начиная с которого весь хвост лежит в интервале. Представьте, что условие проверили только при {lean}`n = N`. Что может пойти не так?

:::fragment
Пусть члены попеременно равны 0 и 1. Для интервала $`(-1/2,1/2)` можно выбрать сколь угодно большой чётный номер, но следующий член снова равен 1.
:::

:::fragment
Какой квантор в {name}`SeqConverges` исключает такой выбор? {fragment}[После выбора порога оценка должна выполняться для каждого {lean}`n ≥ N`.]
:::

```lean -show
end
```

# Как тот же предел записан в mathlib?

```lean -stretch
open Filter Topology

example (u : ℕ → ℝ) (a : ℝ) :
    Tendsto u atTop (𝓝 a) ↔ SeqConverges u a :=
  Metric.tendsto_atTop
```

```lean -show
section
set_option linter.unusedVariables false
variable (a : ℝ)
```

{lean}`atTop (α := ℕ)` описывает достаточно большие индексы. Запись {lean}`𝓝 a` обозначает {lean}`nhds a` — [фильтр окрестностей](https://en.wikipedia.org/wiki/Filter_%28mathematics%29) точки {lean}`a`. В вещественной метрике расстояние равно модулю разности, поэтому подходит {name}`Metric.tendsto_atTop`.

:::fragment
В [Mathlib Phrasebook](https://leanprover-community.github.io/mathlib-phrasebook/) можно найти, как записать знакомое математическое утверждение в mathlib. Этот пример разобран в главе [Filters](https://leanprover-community.github.io/mathlib-phrasebook/Filters/).
:::

```lean -show
end
```

# Постоянная последовательность: выбираем порог

```lean -show
section
set_option linter.unusedVariables false
variable (a : ℝ)
```

Покажем, что последовательность, каждый член которой равен {lean}`a`, сходится к {lean}`a`. Фиксируем произвольную положительную точность. Какой порог можно предъявить?

:::fragment
Подходит {lean}`0`: даже первый член уже равен пределу. После выбора порога всё ещё нужно доказать оценку для произвольного индекса.
:::

:::fragment
Какое расстояние получится при любом индексе? {fragment}[Ноль. Остаётся ровно предположение о положительности точности.]
:::

```lean -show
end
```

# Переводим рассуждение в Lean

```lean -stretch
theorem const_converges (a : ℝ) :
    SeqConverges (fun _ => a) a := by
  -- !fragment 0
  intro ε hε
  -- !fragment 1
  use 0
  -- !fragment 2
  intro n _
  simpa using hε
```

:::fragment (index := 0)
После {leanTactic}`intro ε hε` требуется предъявить порог. Lean видит кванторы, раскрыв определение {name}`SeqConverges`.
:::

:::fragment (index := 2)
{leanTactic}`simpa using hε` упрощает разность одинаковых чисел и модуль нуля. Почему можно завершить доказательство, ни разу не воспользовавшись нижней границей индекса?
:::

# Что даёт гипотеза о сходимости?

```lean -stretch
example (u : ℕ → ℝ) (a ε : ℝ)
    (hu : SeqConverges u a) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε :=
  -- !fragment 0
  hu ε hε
```

Предположим теперь, что предел уже известен. Что можно извлечь из гипотезы, если сообщить ей требуемую точность и доказательство её положительности?

:::fragment (index := 0)
Получаем доказательство существования порога. Как в лекции 2, можно дать имена свидетелю и сопровождающему его свойству.
:::

# Сдвигаем последовательность

```lean -show
section
set_option linter.unusedVariables false
variable (u : ℕ → ℝ) (a c : ℝ) (N : ℕ)
```

Предположим, что {lean}`SeqConverges u a`. Прибавим к каждому члену одно и то же число {lean}`c`. К чему должна сходиться новая последовательность?

:::fragment
К {lean}`a + c`. Для выбранной точности исходная гипотеза даёт порог {lean}`N`. Нужно ли менять порог, если сдвиг очень велик?
:::

```lean -show
end
```

:::fragment
```lean -stretch
example (x a c : ℝ) :
    (x + c) - (a + c) = x - a :=
  add_sub_add_right_eq_sub x a c
```

Прибавление константы сохраняет разность и, следовательно, расстояние до предела.
:::

# Формулируем и доказываем теорему о сдвиге

```lean -stretch
theorem shift_converges (u : ℕ → ℝ) (a c : ℝ)
    (hu : SeqConverges u a) :
    SeqConverges (fun n => u n + c) (a + c) := by
  -- !fragment 0
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  -- !fragment 1
  use N
  -- !fragment 2
  intro n hn
  -- !fragment 3
  simpa using hN n hn
```

:::fragment (index := 1)
{leanTactic}`obtain ⟨N, hN⟩ := hu ε hε` даёт порог и оценку для хвоста. Почему {leanTactic}`use N` допустим до выбора индекса? {fragment (index := 2)}[Порог зависит от точности, а затем один и тот же порог служит для всех индексов хвоста.]
:::

```lean -show
section
set_option linter.unusedVariables false
variable (u : ℕ → ℝ) (a ε : ℝ) (N n : ℕ) (hN : ∀ k ≥ N, |u k - a| < ε)
```

:::fragment (index := 2)
Как получить из {lean}`hN` оценку для этого {lean}`n`?
:::

```lean -show
end
```

# Самостоятельно: один произвольный первый член

```lean -show
section
set_option linter.unusedVariables false
variable (a c : ℝ)
```

У последовательности с индексами от нуля первый член равен {lean}`c`, а все последующие равны {lean}`a`. Сформулируйте её предел. Как выбрать порог, который подойдёт даже при очень большом расстоянии от первого члена до предела?

```lean -show
end
```

:::fragment
```lean -stretch
def changeFirst (a c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then c else a
```

```lean -show
section
set_option linter.unusedVariables false
variable (a c : ℝ)
```

Докажите {lean}`SeqConverges (changeFirst a c) a`. Попробуйте продолжить с выбранным порогом до просмотра решения.

```lean -show
end
```

:::

# Проверяем решение

```lean -stretch
example (a c : ℝ) :
    SeqConverges (changeFirst a c) a := by
  intro ε hε
  -- !fragment 0
  use 1
  intro n hn
  -- !fragment 1
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simpa [changeFirst, hn0] using hε
```

:::fragment (index := 1)
```lean -show
section
set_option linter.unusedVariables false
variable (n : ℕ)
```

При {lean}`1 ≤ n` индекс положителен. Значит, проверка в {name}`changeFirst` выбирает постоянное значение. Могли ли мы взять порог 2?

```lean -show
end
```

:::

# Предел суммы последовательностей

При сдвиге мы прибавляли одно и то же число к каждому члену и к пределу. Теперь складываем две сходящиеся последовательности. Чтобы ошибка суммы была меньше $`\varepsilon`, с какой точностью обратиться к каждой из двух гипотез? {fragment}[Подойдёт $`\varepsilon/2` для каждого слагаемого.]

:::fragment
Для этой точности каждая гипотеза о сходимости даёт свой порог. Чтобы применить обе оценки к одному индексу, он должен лежать в обоих хвостах. Как по двум порогам получить один? {fragment}[Подойдёт их максимум.]
:::

:::fragment
Как теперь оценить ошибку суммы? Вспомните оценку со слайда 11, которую мы получили с помощью {name}`abs_add_le`.
:::

# Дополнительные задачи на дом

```lean -show
section
set_option linter.unusedVariables false
variable (a : ℝ)
```

1. Докажите, что последовательность сходится к {lean}`a`, если начиная с некоторого номера все её члены равны {lean}`a`. Какое предположение позволит повторить доказательство для {name}`changeFirst`?

```lean -show
end
```

```lean -show
-- Для файла примеров
-- Дополнительная задача: докажите сходимость, выбрав порог из гипотезы.
-- example (u : ℕ → ℝ) (a : ℝ) (h : ∃ K : ℕ, ∀ n ≥ K, u n = a) :
--     SeqConverges u a := by
--   sorry
```

2. Запишите в Lean доказательство теоремы о пределе суммы по плану с предыдущего слайда. Аналогичная теорема для произведения сложнее.

```lean -show
-- Для файла примеров
-- Запишите доказательство теоремы о пределе суммы по плану с лекции.
-- example (u v : ℕ → ℝ) (a b : ℝ)
--     (hu : SeqConverges u a) (hv : SeqConverges v b) :
--     SeqConverges (fun n => u n + v n) (a + b) := by
--   sorry
```

# Что почитать

* [Бином Ньютона в mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Sum.html#add_pow).
* [Mathematics in Lean, глава 2 «Basics»](https://leanprover-community.github.io/mathematics_in_lean/C02_Basics.html).
* [Theorem Proving in Lean 4, глава 10 «Type Classes»](https://lean-lang.org/theorem_proving_in_lean4/Type-Classes/).
* [Классы типов для арифметических операций и сравнений](https://lean-lang.org/doc/reference/latest/Type-Classes/Basic-Classes/) в справочнике Lean.
* [Чем отличаются simpa и simp?](https://proofassistants.stackexchange.com/questions/4430/whats-the-difference-between-lean-4s-simpa-and-simp-tactics) Джейсон Рут по шагам показывает, как упрощаются цель и тип применяемой теоремы.
* [Mathematics in Lean, глава 3 «Logic», раздел 3.6 «Sequences and Convergence»](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html#sequences-and-convergence) — доказательства с кванторами в определении предела.
* [Mathlib Phrasebook](https://leanprover-community.github.io/mathlib-phrasebook/) — справочник о том, как записывать знакомые математические понятия и утверждения в mathlib.

```lean -show
end LectureFourSlides
```
