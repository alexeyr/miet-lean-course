import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Лекция 2. Логика, кванторы и множества

Чтобы подготовить примеры, выполните в папке курса:
`lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.Ring.CharZero Mathlib.Tactic.Ring Mathlib.Tactic.Tauto`.
Поставьте курсор на команду или шаг доказательства.
-/

namespace Lecture2

-- Слайд 2. Что такое формальное доказательство?
example (P Q : Prop) (h : P → Q) (hp : P) : Q :=
  h hp

-- Слайд 3. Почему Lean принимает доказательство через ring?
theorem squareSum (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by ring

#check squareSum 3 (-2)

-- Слайд 4. Откуда взялось доказательство?
#print axioms squareSum

theorem squareSumDraft (a b : ℝ) :
    (a + b)^2 = a^2 + 2*a*b + b^2 := by sorry

#print axioms squareSumDraft

-- Слайд 5. Как дать нескольким теоремам общие параметры?
section  -- Можно и с именем: section S … end S.
variable (x y : ℝ)

theorem course_add_comm : x + y = y + x :=
  add_comm x y
end

#check course_add_comm

#check course_add_comm 1 2

-- Слайд 6. Как доказать импликацию с помощью intro?
example (P : Prop) : P → P := by
  intro hp
  exact hp

-- Слайд 7. Конъюнкция: какие доказательства нужны для «и»?
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  And.intro h.right h.left

example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.right
  · exact h.left

-- Слайд 8. Как развернуть доказательство перестановки конъюнктов?
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  have hp : P := h.left
  have hq : Q := h.right
  show Q ∧ P from And.intro hq hp

-- Слайд 9. Дизъюнкция: как доказать «или» и как его использовать?
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

-- Слайд 10. Отрицание: как доказать «ни P, ни Q»?
example (P Q : Prop) (hnp : ¬ P) (hnq : ¬ Q) :
    ¬ (P ∨ Q) := by
  intro h
  cases h with
  | inl hp => exact hnp hp
  | inr hq => exact hnq hq

-- Слайд 11. Классическая логика: как снять двойное отрицание?
example (P : Prop) (hnn : ¬ ¬ P) : P := by
  cases Classical.em P with
  | inl hp => exact hp
  | inr hnp => exact False.elim (hnn hnp)

-- Слайд 12. Равносильность: что нужно доказать в обе стороны?
theorem andSelf (P : Prop) : (P ∧ P) ↔ P := by
  constructor
  -- Какие две цели появились?
  · intro h
    exact h.left
  · intro hp
    exact And.intro hp hp

-- Слайд 13. Как записать те же доказательства термами?
example (P : Prop) : P → P :=
  fun hp => hp

example (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  match h with
  | .inl hp => .inr hp
  | .inr hq => .inl hq

example (P : Prop) : (P ∧ P) ↔ P :=
  Iff.intro
    (fun h => h.left)
    (fun hp => And.intro hp hp)

-- Слайд 14. Как построить доказательство по его типу?
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R :=
  fun f g hp => g (f hp)

-- Слайд 15. Как доказать утверждение для каждого числа?
example : ∀ x : ℝ, x ≤ x := by
  intro x
  exact le_rfl

-- Слайд 16. Как найти лемму по цели?
example : ∀ x : ℝ, x ≤ x := by
  intro x
  exact?

example (x : ℝ) : x ≤ x := by
  apply?

example (x y : ℝ) (h : x = y) : x + 1 = y + 1 := by
  rw?

-- Слайд 17. Как использовать утверждение о всеобщности
example (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x) :
    f 0 = 0 := by
  have h0 := h 0
  rw [neg_zero] at h0
  exact CharZero.eq_neg_self_iff.mp h0

-- Слайд 18. Как доказать, что такое число существует?
example : ∃ x : ℝ, 0 < x := by
  refine ⟨1, ?_⟩
  exact zero_lt_one

-- Слайд 19. Как использовать гипотезу существования?
example (a b : ℝ) (h : ∃ x : ℝ, a < x ∧ x < b) :
    a < b := by
  obtain ⟨x, hx⟩ := h
  exact lt_trans hx.left hx.right

-- Слайд 20. Как сочетаются «для каждого» и «существует»?
#check ∀ x : ℝ, ∃ y : ℝ, x < y

example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  exact lt_add_of_pos_right x zero_lt_one

-- Слайд 21. Какая граница подойдёт сразу для всех аргументов?
def BoundedAbove (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℝ, f x ≤ M

theorem constBound (c : ℝ) :
    BoundedAbove (fun _ => c) := by
  use c
  intro x
  exact le_rfl

-- Слайд 22. Что изменится, если переставить кванторы?
example (f : ℝ → ℝ) :
    ∀ x : ℝ, ∃ M : ℝ, f x ≤ M := by
  intro x
  exact ⟨f x, le_rfl⟩

-- Слайд 23. Как использовать ограниченность в точке?
section

variable (f : ℝ → ℝ)

example (hf : BoundedAbove f) :
    ∃ M : ℝ, f 0 ≤ M := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, hM 0⟩

-- Слайд 24. Прямое доказательство: что следует из гипотезы?
example (hf : BoundedAbove f) :
    ∃ M : ℝ, f 0 ≤ M :=
  match hf with
  | ⟨M, hM⟩ =>
    have h0 : f 0 ≤ M := hM 0
    ⟨M, h0⟩

-- Слайд 25. Какие шаги можно поручить тактике tauto?
example (P : Prop) : (P ∧ P) ↔ P := by
  tauto

example (α : Type) (P Q : α → Prop)
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  tauto

-- Слайд 26. Множество всех верхних границ
def upperBoundsOf (u : ℝ → ℝ) : Set ℝ :=
  {M | ∀ x, u x ≤ M}

example :
    BoundedAbove f ↔ (upperBoundsOf f).Nonempty :=
  Iff.rfl

-- Слайд 27. В какую сторону направлено включение?
variable (g : ℝ → ℝ)

theorem boundsSubset (h : ∀ x, f x ≤ g x) :
    upperBoundsOf g ⊆ upperBoundsOf f := by
  intro M hM x
  exact le_trans (h x) (hM x)

-- Слайд 29. Записываем доказательство в Lean
theorem sumBound
    (hf : BoundedAbove f) (hg : BoundedAbove g) :
    BoundedAbove (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  use M + N
  simp
  intro x
  have hfx : f x ≤ M := hM x
  exact add_le_add hfx (hN x)

-- Слайд 30. Что если функция не ограничена?
example : ¬ BoundedAbove (fun x : ℝ => x) := by
  intro h
  obtain ⟨M, hM⟩ := h
  have hle : M + 1 ≤ M := hM (M + 1)
  have hlt : M < M + 1 :=
    lt_add_of_pos_right M zero_lt_one
  exact (not_lt_of_ge hle) hlt

-- Слайд 31. Самостоятельно: прибавляем константу
-- Докажите BoundedAbove (fun x => f x + c), если hf : BoundedAbove f и c : ℝ.
-- Сначала выберите границу явно, затем попробуйте применить sumBound и constBound.

-- Слайд 32. Проверяем решения
example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) := by
  obtain ⟨M, hM⟩ := hf
  use M + c
  intro x
  exact add_le_add (hM x) (le_refl c)

example (hf : BoundedAbove f) (c : ℝ) :
    BoundedAbove (fun x => f x + c) :=
  sumBound f (fun _ => c) hf (constBound c)

end

-- Слайд 33. Как выбрать следующий шаг доказательства?
section
variable {P Q : Prop} {α : Type} {A : α → Prop} {a b : α}

example : True := by trivial
example (h : False) : P := by cases h
example (hp : P) (hn : ¬ P) : False := by
  exact hn hp
example : P → P := by
  intro hp
  exact hp
example (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
example (h : ¬ P) (hp : P) : False := by
  apply h
  exact hp
example (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp
example (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => right; exact hp
  | inr hq => left; exact hq
example (h : P ↔ Q) (hq : Q) : P := by
  rw [h]
  exact hq
example (h : P ↔ Q) (hp : P) : Q := by
  rw [← h]
  exact hp
example (h : ∀ x, A x) (a b : α) : A a ∧ A b := by
  have ha := h a
  exact ⟨ha, h b⟩
example (h : ∃ x, A x) : ∃ x, A x := by
  obtain ⟨x, hx⟩ := h
  use x
example (a : α) (ha : A a) : ∃ x, A x := by
  use a
example (h : a = b) (hb : A b) : A a := by
  rw [h]
  exact hb
example : ∀ x : α, x = x := by
  intro x
  rfl
end

end Lecture2
