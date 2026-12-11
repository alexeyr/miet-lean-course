import CourseSlides
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open VersoSlides CourseSlides

set_option verso.code.warnLineLength 110

#doc (Slides) "Неравенства над ℝ" =>

# Неравенства над ℝ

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

При индексе 0 все множители дают второе основание. При индексе 1 можно выбрать первую или вторую скобку.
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
instance ringInvolution {R : Type} [Ring R] : Involution R where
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

# Как оценить удвоенное произведение?

```lean -show
section
set_option linter.unusedVariables false
variable (a b : ℝ)
```

Докажем, что для любых вещественных чисел {lean}`a` и {lean}`b` выполнено {lean}`2*a*b ≤ a^2 + b^2`. Какие свойства вещественных чисел помогут сравнить эти выражения?

:::fragment (index := 0)
Вычтем левую часть из правой. Если разность неотрицательна, какое заключение можно сделать о самих частях?
:::

:::fragment (index := 1)
```lean -stretch
example (x y : ℝ) : 0 ≤ y - x ↔ x ≤ y := sub_nonneg
```

По {name}`sub_nonneg` достаточно доказать {lean}`0 ≤ a^2 + b^2 - 2*a*b`. Как узнать знак этой разности?
:::

```lean -show
end
```

# Почему разность неотрицательна?

```lean -show
section
set_option linter.unusedVariables false
variable (a b : ℝ)
```

Как представить {lean}`a^2 + b^2 - 2*a*b` в виде квадрата?

:::fragment (index := 0)
```lean -stretch
example (a b : ℝ) :
    a^2 + b^2 - 2*a*b = (a-b)^2 := by ring
```

Тактика {leanTactic}`ring` проверила тождество. Какое свойство квадрата теперь завершает доказательство?
:::

:::fragment (index := 1)
```lean -stretch
example (a b : ℝ) : 0 ≤ (a-b)^2 := sq_nonneg (a-b)
```

Лемма {name}`sq_nonneg` использует порядок, согласованный с умножением: квадрат любого вещественного числа неотрицателен.
:::

```lean -show
end
```

# Собираем доказательство оценки

```lean -stretch
theorem two_mul_bound (a b : ℝ) :
    2*a*b ≤ a^2 + b^2 := by
  -- !fragment 0
  apply sub_nonneg.mp
  -- !fragment 1
  calc
    0 ≤ (a-b)^2 := sq_nonneg _
    _ = a^2 + b^2 - 2*a*b := by ring
```

:::fragment (index := 0)
После {leanTactic}`apply sub_nonneg.mp` прочитайте новую цель. Каким выражением удобно связать её левую и правую части?
:::

# Какие шаги может взять на себя автоматизация?

```lean -stretch
example (a b : ℝ) : 2*a*b ≤ a^2 + b^2 := by
  -- !fragment 0
  nlinarith [sq_nonneg (a-b)]
```

```lean -show
section
set_option linter.unusedVariables false
variable (a b : ℝ)
```

:::fragment (index := 0)
Тактика {leanTactic}`nlinarith` ищет в цели и гипотезах квадраты. Здесь она автоматически добавляет {lean}`0 ≤ a^2` и {lean}`0 ≤ b^2`.

Квадрат {lean}`(a-b)^2` в исходной цели не встречается. Мы передаём {lean}`sq_nonneg (a-b)` явно. Затем {leanTactic}`nlinarith` приводит полиномы в цели и гипотезах к нормальной форме и выводит нужное неравенство.
:::

```lean -show
end
```

# Две пары вещественных чисел

Возьмём векторы с координатами (1, 2) и (3, 4). Квадрат их скалярного произведения равен 121. Чему равно произведение квадратов их длин?

:::fragment
```lean -stretch
#eval (1^2 + 2^2) * (3^2 + 4^2)
```

{leanResult}`125`. Разность равна 4. Как получить её в виде квадрата из координат этих же векторов?
:::

:::fragment
Перемножим координаты крест-накрест. Разность произведений равна {lean}`(1 : ℤ)*4 - 2*3`, а её квадрат равен 4.
:::

# Как найти квадрат в общем случае?

```lean -show
section
set_option linter.unusedVariables false
variable (a b c d : ℝ)
```

Из {lean}`(a^2+b^2)*(c^2+d^2)` вычтем {lean}`(a*c+b*d)^2`. Какие слагаемые сократятся, если раскрыть скобки?

:::fragment (index := 0)
Останется {lean}`a^2*d^2 - 2*(a*d)*(b*c) + b^2*c^2`. {fragment (index := 1)}[Узнаёте квадрат разности?]
:::

:::fragment (index := 2)
```lean -stretch
theorem gap_identity (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 =
      (a*d-b*c)^2 := by ring
```
:::

```lean -show
end
```

# Неравенство Коши — Буняковского

```lean -stretch
theorem cauchy_two (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  -- !fragment 0
  apply sub_nonneg.mp
  -- !fragment 1
  rw [gap_identity]
  -- !fragment 2
  exact sq_nonneg _
```

:::fragment (index := 0)
Цель теперь говорит о знаке разности. Какое равенство из предыдущего слайда к ней применимо?
:::

:::fragment (index := 1)
После переписывания от четырёх переменных осталось одно выражение под квадратом.
:::

# Когда достигается равенство?

При каких координатах разность между частями неравенства обращается в ноль? Сформулируйте условие без деления, чтобы оно работало и для нулевого вектора.

:::fragment (index := 0)
```lean -stretch
example (a b c d : ℝ) :
    (a*c+b*d)^2 = (a^2+b^2)*(c^2+d^2) ↔
      a*d = b*c := by
  -- !fragment 1
  rw [eq_comm (a := (a*c+b*d)^2), ← sub_eq_zero,
      gap_identity, sq_eq_zero_iff, sub_eq_zero]
```
:::

:::fragment (index := 1)
У {name}`sq_eq_zero_iff` обе стороны связаны равносильностью. Переписывание заменяет равенство квадрата нулю равенством его основания нулю.
:::

# Проверьте два крайних случая

Что станет с неравенством, если второй вектор совпадает с первым? А если поменять координаты местами и изменить знак одной из них?

:::fragment
```lean -stretch
example (a b : ℝ) : a*b = b*a := mul_comm _ _
example (a b : ℝ) : a*(-b) + b*a = 0 := by ring
```

В первом случае условие равенства выполнено. Во втором скалярное произведение равно нулю. Когда в этом случае тоже достигается равенство?
:::

:::fragment
Только для нулевого вектора: произведение квадратов длин здесь равно квадрату суммы квадратов координат.
:::

# Самостоятельно: ещё одна оценка

Докажите над вещественными числами, что квадрат суммы не превосходит удвоенной суммы квадратов. Как связать эту цель с уже доказанной оценкой произведения?

:::fragment
```lean -stretch
example (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  -- !fragment 1
  nlinarith [two_mul_bound a b]
```
:::

:::fragment (index := 1)
Другой путь — подставить в {name}`cauchy_two` координаты (1, 1) в качестве второго вектора. Попробуйте провести это доказательство самостоятельно.
:::

# Что почитать и попробовать

* [Бином Ньютона в mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Sum.html#add_pow). Дополнительная задача: выпишите шаг индукции и найдите, где потребуется тождество Паскаля.
* [Mathematics in Lean, глава 2 «Basics»](https://leanprover-community.github.io/mathematics_in_lean/C02_Basics.html). В разделах об упорядоченных кольцах и неравенствах найдите другие применения неотрицательности квадрата.
* [Theorem Proving in Lean 4, глава 10 «Type Classes»](https://lean-lang.org/theorem_proving_in_lean4/Type-Classes/). Как объявлять классы и экземпляры и как Lean находит экземпляр по типу.
* [Классы типов для арифметических операций и сравнений](https://lean-lang.org/doc/reference/latest/Type-Classes/Basic-Classes/) в справочнике Lean.

```lean -show
end LectureFourSlides
```

