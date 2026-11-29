import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Лекция 2. Логика, кванторы и множества

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Tauto`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture2

-- Слайд 1. Что такое формальное доказательство?
example (P Q : Prop) (h : P → Q) (hp : P) : Q :=
  h hp

-- Слайд 2. Почему Lean принимает доказательство через ring?
theorem squareSum (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by ring

#check squareSum 3 (-2)

-- Слайд 3. Откуда взялось доказательство?
#print axioms squareSum

theorem squareSumDraft (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by sorry

#print axioms squareSumDraft

-- Слайд 4. Как дать нескольким теоремам общие параметры?
section  -- Можно и с именем: section S … end S.
variable (x y : ℝ)

theorem course_add_comm : x + y = y + x := add_comm x y
end

#check course_add_comm

#check course_add_comm 1 2

-- Слайд 5. Как доказать импликацию с помощью intro?
example (P : Prop) : P → P := by
  intro hp
  exact hp

-- Слайд 6. Конъюнкция: какие доказательства нужны для «и»?
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  And.intro h.right h.left

-- Слайд 7. Дизъюнкция: как доказать «или» и как его использовать?
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

-- Слайд 8. Отрицание: как доказать «ни P, ни Q»?
example (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q) : ¬ (P ∨ Q) := by
  intro h
  cases h with
  | inl hp => exact hnp hp
  | inr hq => exact hnq hq

-- Слайд 9. Равносильность: что нужно доказать в обе стороны?
theorem andSelf (P : Prop) : (P ∧ P) ↔ P := by
  constructor
  · intro h
    exact h.left
  · intro hp
    exact And.intro hp hp

-- Слайд 10. Что значит «для каждого»?
#check ∀ x : ℝ, ∃ y : ℝ, x < y

-- Слайд 11. Предъявляем свидетеля
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  refine ⟨x + 1, ?_⟩
  exact lt_add_of_pos_right x zero_lt_one

-- Слайд 12. Какая граница подойдёт сразу для всех аргументов?
def BoundedAbove (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℝ, f x ≤ M

-- Слайд 13. Доказываем ограниченность константы
theorem constBound (c : ℝ) : BoundedAbove (fun _ => c) := by
  refine ⟨c, ?_⟩
  intro x
  exact le_rfl

-- Слайд 14. Что изменится, если переставить кванторы?
example (f : ℝ → ℝ) : ∀ x : ℝ, ∃ M : ℝ, f x ≤ M := by
  intro x
  exact ⟨f x, le_rfl⟩

-- Слайд 15. Как применить оценку в конкретной точке?
section

variable (f : ℝ → ℝ)

example (M : ℝ) (hM : ∀ x, f x ≤ M) : f 2 ≤ M := by
  exact hM 2

-- Слайд 16. Как разобрать гипотезу существования?
example (hf : BoundedAbove f) : ∃ M : ℝ, f 0 ≤ M := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, hM 0⟩

-- Слайд 17. Прямое доказательство: что следует из гипотезы?
example (hf : BoundedAbove f) : ∃ M : ℝ, f 0 ≤ M :=
  match hf with
  | ⟨M, hM⟩ =>
    have h0 : f 0 ≤ M := hM 0
    ⟨M, h0⟩

-- Слайд 18. Какие шаги можно поручить тактике tauto?
example (P : Prop) : (P ∧ P) ↔ P := by
  tauto

example (P Q : ℝ → Prop) (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  tauto

-- Слайд 19. Множество всех верхних границ
def upperBoundsOf (u : ℝ → ℝ) : Set ℝ :=
  {M | ∀ x, u x ≤ M}

example : BoundedAbove f ↔ (upperBoundsOf f).Nonempty := Iff.rfl

-- Слайд 20. В какую сторону направлено включение?
variable (g : ℝ → ℝ)

theorem boundsSubset (h : ∀ x, f x ≤ g x) :
    upperBoundsOf g ⊆ upperBoundsOf f := by
  intro M hM x
  exact le_trans (h x) (hM x)

-- Слайд 22. Записываем доказательство в Lean
theorem sumBound (hf : BoundedAbove f) (hg : BoundedAbove g) :
    BoundedAbove (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨M + N, ?_⟩
  intro x
  have hx : f x ≤ M := hM x
  exact add_le_add hx (hN x)

-- Слайд 23. Что если функция не ограничена?
example : ¬ BoundedAbove (fun x : ℝ => x) := by
  intro h
  obtain ⟨M, hM⟩ := h
  have hle : M + 1 ≤ M := hM (M + 1)
  have hlt : M < M + 1 := lt_add_of_pos_right M zero_lt_one
  exact (not_lt_of_ge hle) hlt

-- Слайд 24. Самостоятельно: прибавляем константу
-- Докажите BoundedAbove (fun x => f x + c), если hf : BoundedAbove f и c : ℝ.
-- Сначала выберите границу явно, затем попробуйте применить sumBound и constBound.

-- Слайд 25. Проверяем решения
example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M + c, ?_⟩
  intro x
  exact add_le_add (hM x) (le_refl c)

example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) :=
  sumBound f (fun _ => c) hf (constBound c)

end

end Lecture2
