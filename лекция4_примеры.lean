import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Лекция 4. Алгебраические структуры и предел последовательности

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Data.Nat.Choose.Sum Mathlib.Tactic.Ring Mathlib.Topology.MetricSpace.Pseudo.Defs`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture4

-- Слайд 2. От квадрата суммы к произвольной степени
example (a b : ℝ) (n : ℕ) :
    (a + b)^n = ∑ k ∈ Finset.range (n + 1),
      n.choose k * a^k * b^(n-k) := by
  rw [add_pow]
  ac_rfl

-- Слайд 3. Выпишем сумму для квадрата
#eval List.range 3
#eval [0, 1, 2].map (Nat.choose 2 ·)

example (a b : ℝ) :
    (a + b)^2 = b^2 + 2*a*b + a^2 := by ring

-- Слайд 4. На каком шаге нужна коммутативность?
example {R : Type} [Ring R] (a b : R) :
    (a + b)^2 = (a*a + a*b) + (b*a + b*b) := by
  rw [pow_two, add_mul, mul_add, mul_add]

-- Слайд 5. Одно доказательство для разных колец
example {R : Type} [CommRing R] (a b : R) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

#synth CommRing ℤ
#synth CommRing ℝ

-- Слайд 6. Как объявить класс с законом?
class Involution (α : Type) where
  act : α → α
  act_act (x : α) : act (act x) = x

instance : Involution ℤ where
  act x := -x
  act_act x := neg_neg x

#synth Involution ℤ
#eval Involution.act (7 : ℤ)

-- Слайд 7. Как задать инволюцию для любого кольца?
instance ringInvolution {R : Type} [Ring R] :
    Involution R where
  act x := -x
  act_act x := neg_neg x

#synth Involution ℝ
example (x : ℝ) : Involution.act x = -x := rfl

-- Слайд 9. Что означает верхняя граница для модуля?
example (t M : ℝ) : |t| ≤ M ↔ t ≤ M ∧ -t ≤ M :=
  abs_le'

-- Слайд 10. Доказываем неравенство треугольника
theorem triangle (x y : ℝ) : |x+y| ≤ |x| + |y| := by
  apply abs_le'.mpr
  constructor
  · exact add_le_add (le_abs_self x) (le_abs_self y)
  · simpa only [neg_add] using
      add_le_add (neg_le_abs x) (neg_le_abs y)

example (x y : ℝ) : -(x+y) ≤ |x|+|y| := by
  simp only [neg_add]
  exact add_le_add (neg_le_abs x) (neg_le_abs y)

-- Слайд 11. Две ошибки в одной оценке
example (x y a b : ℝ) :
    |(x+y)-(a+b)| ≤ |x-a| + |y-b| := by
  have h : (x+y)-(a+b) = (x-a)+(y-b) := by ring
  rw [h]
  exact abs_add_le _ _

-- Слайд 12. Самостоятельно: через промежуточную точку
example (x y z : ℝ) : |x-y| ≤ |x-z| + |z-y| := by
  calc
    |x-y| = |(x-z)+(z-y)| := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := abs_add_le _ _

-- Слайд 14. Записываем определение
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ n ≥ N, |u n - a| < ε

-- Слайд 15. Переводим расстояние в принадлежность
example (x a ε : ℝ) :
    |x - a| < ε ↔
      x ∈ Set.Ioo (a - ε) (a + ε) :=
  calc
    |x - a| < ε ↔ x ∈ Metric.ball a ε := Iff.rfl
    _ ↔ x ∈ Set.Ioo (a - ε) (a + ε) := by
      rw [Real.ball_eq_Ioo]

-- Слайд 17. Как тот же предел записан в mathlib?
open Filter Topology

example (u : ℕ → ℝ) (a : ℝ) :
    Tendsto u atTop (𝓝 a) ↔ SeqConverges u a :=
  Metric.tendsto_atTop

-- Слайд 19. Переводим рассуждение в Lean
theorem const_converges (a : ℝ) :
    SeqConverges (fun _ => a) a := by
  intro ε hε
  use 0
  intro n _
  simpa using hε

-- Слайд 20. Что даёт гипотеза о сходимости?
example (u : ℕ → ℝ) (a ε : ℝ)
    (hu : SeqConverges u a) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε :=
  hu ε hε

-- Слайд 21. Сдвигаем последовательность
example (x a c : ℝ) :
    (x + c) - (a + c) = x - a :=
  add_sub_add_right_eq_sub x a c

-- Слайд 22. Формулируем и доказываем теорему о сдвиге
theorem shift_converges (u : ℕ → ℝ) (a c : ℝ)
    (hu : SeqConverges u a) :
    SeqConverges (fun n => u n + c) (a + c) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  use N
  intro n hn
  simpa using hN n hn

-- Слайд 23. Самостоятельно: один произвольный первый член
def changeFirst (a c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then c else a

-- Слайд 24. Проверяем решение
example (a c : ℝ) :
    SeqConverges (changeFirst a c) a := by
  intro ε hε
  use 1
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simpa [changeFirst, hn0] using hε

-- Слайд 26. Дополнительные задачи на дом
-- Дополнительная задача: докажите сходимость, выбрав порог из гипотезы.
-- example (u : ℕ → ℝ) (a : ℝ) (h : ∃ K : ℕ, ∀ n ≥ K, u n = a) :
--     SeqConverges u a := by
--   sorry

-- Запишите доказательство теоремы о пределе суммы по плану с лекции.
-- example (u v : ℕ → ℝ) (a b : ℝ)
--     (hu : SeqConverges u a) (hv : SeqConverges v b) :
--     SeqConverges (fun n => u n + v n) (a + b) := by
--   sorry

end Lecture4
