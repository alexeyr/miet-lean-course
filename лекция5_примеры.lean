import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Лекция 5. Предел суммы

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Ring Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.MetricSpace.Pseudo.Defs`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture5

-- Слайд 2. Что требуется от суммы?
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ i ≥ N, |u i - a| < ε

variable {u v : ℕ → ℝ} {a b : ℝ}

theorem seqAddDraft (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n + v n) (a + b) :=
  by sorry

example (n : ℕ) : (u + v) n = u n + v n := rfl

-- Слайд 4. Два хвоста последовательностей
#eval max 12 7

-- Слайд 6. Откуда берётся ошибка суммы?
theorem sumError (x y a b : ℝ) :
    |(x + y) - (a + b)| ≤ |x - a| + |y - b| := by
  calc |(x + y) - (a + b)|
    _ = |(x - a) + (y - b)| := by
      congr
      ring
    _ ≤ |x - a| + |y - b| := abs_add_le _ _

-- Слайд 7. Две строгие оценки
variable {x y ε : ℝ}

example (hx : |x - a| < ε / 2)
    (hy : |y - b| < ε / 2) :
    |x - a| + |y - b| < ε := by
  have h := add_lt_add hx hy
  simpa using h

-- Слайд 8. Где возникает строгое неравенство?
theorem sumClose (hx : |x - a| < ε / 2)
    (hy : |y - b| < ε / 2) :
    |(x + y) - (a + b)| < ε := by
  calc
    |(x + y) - (a + b)|
        ≤ |x - a| + |y - b| := sumError x y a b
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := add_halves ε

-- Слайд 9. Как использовать максимум?
variable {M N i : ℕ}

example (hi : max M N ≤ i) : M ≤ i :=
  le_trans (le_max_left M N) hi

example (hi : max M N ≤ i) : N ≤ i :=
  le_trans (le_max_right M N) hi

-- Слайд 10. Максимум и конъюнкция
example : max M N ≤ i ↔ M ≤ i ∧ N ≤ i :=
  max_le_iff

example (hi : max M N ≤ i) : N ≤ i := by
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  exact hN

example (hM : M ≤ i) (hN : N ≤ i) :
    max M N ≤ i :=
  max_le_iff.mpr ⟨hM, hN⟩

-- Слайд 11. Свойство выполняется на хвосте
def OnTail (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, P i

example : OnTail (fun n => 10 < n) := by
  use 11
  intro n hn
  exact hn

-- Слайд 12. Где стоит квантор существования?
example : SeqConverges u a ↔
    ∀ ε : ℝ, 0 < ε →
      OnTail (fun n => |u n - a| < ε) :=
  Iff.rfl

-- Слайд 13. Пересечение двух хвостов
theorem OnTail.both {P Q : ℕ → Prop}
    (hp : OnTail P) (hq : OnTail Q) :
    OnTail (fun i => P i ∧ Q i) := by
  obtain ⟨M, hP⟩ := hp
  obtain ⟨N, hQ⟩ := hq
  use max M N
  intro i hi
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  exact ⟨hP i hM, hQ i hN⟩

-- Слайд 14. Переходим к следствию на том же хвосте
theorem OnTail.imp {P Q : ℕ → Prop}
    (hp : OnTail P) (h : ∀ i, P i → Q i) :
    OnTail Q := by
  obtain ⟨N, hN⟩ := hp
  use N
  intro i hi
  exact h i (hN i hi)

-- Слайд 15. Запрашиваем две оценки
example (hu : SeqConverges u a) (hε : 0 < ε) :
    OnTail (fun n => |u n - a| < ε / 2) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  exact hu (ε / 2) hhalf

example (hv : SeqConverges v b) (hε : 0 < ε) :
    OnTail (fun n => |v n - b| < ε / 2) :=
  hv (ε / 2) (half_pos hε)

-- Слайд 16. Собираем доказательство
theorem seqAdd (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (u + v) (a + b) := by
  intro ε hε
  have hhalf := half_pos hε
  have h := OnTail.both (ha (ε / 2) hhalf)
    (hb (ε / 2) hhalf)
  apply OnTail.imp h
  intro n hn
  exact sumClose hn.left hn.right

-- Слайд 17. Доказательство прямо по определению
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun i => u i + v i) (a + b) := by
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨M, hu⟩ := ha (ε / 2) hhalf
  obtain ⟨N, hv⟩ := hb (ε / 2) hhalf
  use max M N
  intro i hi
  obtain ⟨hM, hN⟩ := max_le_iff.mp hi
  exact sumClose (hu i hM) (hv i hN)

-- Слайд 18. Как использовать доказанную теорему?
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n + v n + u n)
      (a + b + a) := by
  have hab := seqAdd ha hb
  exact seqAdd hab ha

-- Слайд 19. Переписываем выражение для предела
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n + v n + u n)
      (2 * a + b) := by
  have he : 2 * a + b = a + b + a := by ring
  rw [he]
  exact seqAdd (seqAdd ha hb) ha

example : (fun n => 2 * u n + v n) =
    (fun n => u n + v n + u n) := by
  funext n
  ring

-- Слайд 20. От определения к библиотеке
open Filter Topology

theorem limitIff :
    Tendsto u atTop (𝓝 a) ↔ SeqConverges u a :=
  Metric.tendsto_atTop

example (ha : SeqConverges u a) :
    Tendsto u atTop (𝓝 a) :=
  limitIff.mpr ha

-- Слайд 21. Предел суммы в mathlib
example (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n + v n) atTop
      (𝓝 (a + b)) :=
  ha.add hb

-- Слайд 22. Возвращаемся к исходной формулировке
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (u + v) (a + b) := by
  rw [← limitIff] at ha hb ⊢
  exact ha.add hb

-- Слайд 23. Самостоятельно: предел разности
theorem seqNeg (ha : SeqConverges u a) :
    SeqConverges (fun i => -u i) (-a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  use N
  intro i hi
  rw [neg_sub_neg, abs_sub_comm]
  exact hN i hi

-- Слайд 24. Проверяем решение
example (ha : SeqConverges u a)
    (hb : SeqConverges v b) :
    SeqConverges (fun n => u n - v n) (a - b) :=
  seqAdd ha (seqNeg hb)

example (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n - v n) atTop
      (𝓝 (a - b)) :=
  ha.sub hb

-- Слайд 25. Задачи на дом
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

end Lecture5
