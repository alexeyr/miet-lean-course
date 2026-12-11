import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Лекция 4. Неравенства над ℝ

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Data.Nat.Choose.Sum Mathlib.Tactic.Ring Mathlib.Tactic.Linarith`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture4

-- Слайд 1. От квадрата суммы к произвольной степени
example (a b : ℝ) (n : ℕ) :
    (a + b)^n = ∑ k ∈ Finset.range (n + 1),
      n.choose k * a^k * b^(n-k) := by
  rw [add_pow]
  ac_rfl

-- Слайд 2. Выпишем сумму для квадрата
#eval List.range 3
#eval [0, 1, 2].map (Nat.choose 2 ·)

example (a b : ℝ) :
    (a + b)^2 = b^2 + 2*a*b + a^2 := by ring

-- Слайд 3. На каком шаге нужна коммутативность?
example {R : Type} [Ring R] (a b : R) :
    (a + b)^2 = (a*a + a*b) + (b*a + b*b) := by
  rw [pow_two, add_mul, mul_add, mul_add]

-- Слайд 4. Одно доказательство для разных колец
example {R : Type} [CommRing R] (a b : R) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

#synth CommRing ℤ
#synth CommRing ℝ

-- Слайд 5. Как объявить класс с законом?
class Involution (α : Type) where
  act : α → α
  act_act (x : α) : act (act x) = x

instance : Involution ℤ where
  act x := -x
  act_act x := neg_neg x

#synth Involution ℤ
#eval Involution.act (7 : ℤ)

-- Слайд 6. Как задать инволюцию для любого кольца?
instance ringInvolution {R : Type} [Ring R] : Involution R where
  act x := -x
  act_act x := neg_neg x

#synth Involution ℝ
example (x : ℝ) : Involution.act x = -x := rfl

-- Слайд 7. Как оценить удвоенное произведение?
example (x y : ℝ) : 0 ≤ y - x ↔ x ≤ y := sub_nonneg

-- Слайд 8. Почему разность неотрицательна?
example (a b : ℝ) :
    a^2 + b^2 - 2*a*b = (a-b)^2 := by ring

example (a b : ℝ) : 0 ≤ (a-b)^2 := sq_nonneg (a-b)

-- Слайд 9. Собираем доказательство оценки
theorem two_mul_bound (a b : ℝ) :
    2*a*b ≤ a^2 + b^2 := by
  apply sub_nonneg.mp
  calc
    0 ≤ (a-b)^2 := sq_nonneg _
    _ = a^2 + b^2 - 2*a*b := by ring

-- Слайд 10. Какие шаги может взять на себя автоматизация?
example (a b : ℝ) : 2*a*b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b)]

-- Слайд 11. Две пары вещественных чисел
#eval (1^2 + 2^2) * (3^2 + 4^2)

-- Слайд 12. Как найти квадрат в общем случае?
theorem gap_identity (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 =
      (a*d-b*c)^2 := by ring

-- Слайд 13. Неравенство Коши — Буняковского
theorem cauchy_two (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  apply sub_nonneg.mp
  rw [gap_identity]
  exact sq_nonneg _

-- Слайд 14. Когда достигается равенство?
example (a b c d : ℝ) :
    (a*c+b*d)^2 = (a^2+b^2)*(c^2+d^2) ↔
      a*d = b*c := by
  rw [eq_comm (a := (a*c+b*d)^2), ← sub_eq_zero,
      gap_identity, sq_eq_zero_iff, sub_eq_zero]

-- Слайд 15. Проверьте два крайних случая
example (a b : ℝ) : a*b = b*a := mul_comm _ _
example (a b : ℝ) : a*(-b) + b*a = 0 := by ring

-- Слайд 16. Самостоятельно: ещё одна оценка
example (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [two_mul_bound a b]

end Lecture4
