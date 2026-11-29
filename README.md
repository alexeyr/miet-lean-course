# Программирование и доказательства на Lean 4

Материалы курса МИЭТ. В интерактивных слайдах можно щёлкнуть по команде Lean или шагу доказательства и увидеть результат или текущую цель. Те же примеры можно менять и проверять в редакторе.

| Лекция | Слайды для браузера | PDF | Примеры для редактора | Lean Web |
| --- | --- | --- | --- | --- |
| 1. Вычисления, утверждения и доказательства | [Открыть после скачивания](лекция1_слайды/index.html) | [лекция1.pdf](лекция1.pdf) | [лекция1_примеры.lean](лекция1_примеры.lean) | [Открыть примеры][lean-web-1] |
| 2. Логика, кванторы и множества (черновик) | [Открыть после скачивания](лекция2_слайды/index.html) | [лекция2.pdf](лекция2.pdf) | [лекция2_примеры.lean](лекция2_примеры.lean) | |

## Как работать с материалами

1. Клонируйте [репозиторий курса](https://github.com/alexeyr/miet-lean-course) командой `git clone https://github.com/alexeyr/miet-lean-course.git`. Можно также скачать архив через **Code → Download ZIP** и распаковать его.
2. Откройте слайды из таблицы выше в браузере. Стрелка вправо показывает следующий шаг. В PDF нет интерактивных подсказок.
3. Для работы с примерами установите [VS Code](https://code.visualstudio.com/download) и [расширение Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4). Подойдёт и [VSCodium](https://vscodium.com/) с [расширением из Open VSX](https://open-vsx.org/extension/leanprover/lean4).
4. Откройте в редакторе главную папку репозитория, затем `лекция1_примеры.lean`. При первой установке Lean выберите в меню **∀ → Documentation → Show Setup Guide**. В терминале выполните команду загрузки кэша mathlib, приведённую в начале файла с примерами.
5. Поставьте курсор на команду или шаг доказательства и посмотрите в InfoView.

Чтобы работать без установки Lean, откройте примеры по ссылке в столбце **Lean Web**.

Для показа на другом компьютере скопируйте целиком папку `лекция1_слайды` и откройте в ней `index.html`.

Во время показа нажмите `?` для справки по клавишам. Клавиша `F` включает полноэкранный режим, `O` открывает обзор слайдов, а `G` позволяет перейти к слайду по номеру.

## Как собрать все лекции

Для сборки нужны Lean с Lake и Python 3.11 или новее. Версию Lean задаёт `lean-toolchain`, версии библиотек закреплены в `lake-manifest.json`. Для экспорта PDF на компьютере автора нужны Google Chrome и пакет Playwright. Установите пакет один раз:

```sh
python -m pip install playwright
```

Из корня репозитория выполните

```sh
python build.py
```

Скрипт по порядку запускает все цели вида `lectureN-slides` из `lakefile.toml`, записывает презентации в каталоги `лекцияN_слайды/`, извлекает примеры в `лекцияN_примеры.lean` и проверяет каждый такой файл с помощью Lean. Для новой лекции добавьте цель с очередным номером и файл запуска по образцу `лекция1_слайды.lean`. Общая тема задана в `CourseSlides.lean`.

При полной сборке Chrome печатает каждую презентацию в PDF через режим печати reveal.js. Каждый шаг раскрытия занимает отдельную страницу, поэтому примеры и ответы появляются в том же порядке, что и в браузере. PDF лежит рядом с исходником лекции. Команда `python build.py --no-pdf` собирает HTML и примеры без Chrome и Playwright.

## Как обновить примеры

Редактируйте [исходник слайдов первой лекции](лекция1_вычисления_утверждения_и_доказательства.lean). Чтобы извлечь и проверить примеры отдельно, выполните

```sh
python build.py --examples-only
```

Каждый заголовок верхнего уровня задаёт слайд. Титульный слайд имеет номер 0. В файл примеров попадают блоки `lean` в порядке показа, включая пошаговые раскрытия. Заведомо ошибочные блоки с `+error` становятся комментариями, чтобы студент мог раскомментировать их и увидеть ошибку. Учебный пример с `sorry` даёт ожидаемое предупреждение.

Скрытые блоки `-show` обычно задают контекст для подсветки. Если скрытый блок содержит команду или подсказку для студенческого файла, начните его строкой `-- Для файла примеров`.

Ссылку в столбец **Lean Web** добавляйте после завершения работы над лекцией. В ней сохранена копия примеров на момент создания ссылки.

[lean-web-1]: https://live.lean-lang.org/#project=mathlib-stable&codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAlAUyXXyNIChRJZEUNscAVJEmUisAB2Acybho8ZGky4AMsOpQAguhGUsUJDmlRgADxwARSgDNCDBgHoAtAEI4AYjiBsEECsIIC4QQGIggDhBA8iBwAIw4cIBIIIDSIIDiID6AgiCA3CBugLwg%2FgA0cIDCIIBCIIBMIG6AAiCAbCCALCBJ%2FnA%2BcEWAfCAegAwggOwgtZlucYAyIDE5tZaA5CCZVYCMIOFwgPwgVUWAzCBVfdk%2Bma0jeT6APCD54WnZ4aNxyc1w2SO1wx5ucB7peTG1AFwMAAboSADWlHCU%2Bi8kvKgv6lLssnRiGQqDRAaQ2DJODw%2BAJyMIRBCOPJFEgVGoNFodCg9IYTOZbjgGIB8ECqHVq2VauzOFyqeTgiVqpyqS1qiSK6XKcQqgAkQWrjSo1BpNFrtTqEmxWSxCJAgSiEMC8F5ySh8ACuUEogUsNhscEAhCBxWqAThAikEQoBiEDJiSq2TqcGVSCEezgADUAMpwADCEAAJi8fFzXW7vT7gKqQAwdXBAHggmQ8eSqRt2w0OZ1O50uzrybiKtQ8fWzaUazSWcEAsiB9TJwQAiIMa4oTI7qDcbTQAmEJE%2FIbE4eZmsopDfYOp0ABQeAE8RFAIKqhD6GI5KAA3GhwVtwADUcAAzHAAFRwAAslkXK%2FQcAAFOut9uAJT7o8nkjfEiPS%2FXnf3g%2FHxv6w0mncQgiPJagKUo%2FDSTIfGGIYKnSZJcgudIlnCBdnxVN8ADkUCfF83y4ccwEobUm3%2FU1DyAqJZlZHwTgqKCYLgKphnyfsbTQvD3zgK44AASSEGB711AB2E9l1XK9uL4gShLgUSOIwtc4BEsSzyUlSF3E89JJ47DBOUy9hKk%2FjBJIv8WzgABWDtFlyEpkhOBj2McdDXy43SUFki8jJ4kzbzM5sAIANhCaNhmzEoEgcmt4O8HwfAYP1TDgJAfR9AB5IQXgvJ0PP0vLuIAXgYOA4CdLctU0tTUoyrLH1%2FQLTWEmzliSUo6LgGJe36DwEqSuBCAAR1VVFstyuA9PvAqrkKsqHyEVTVyGkaNR3TcgiqpbhtGy9dwq%2FzTy2lbsuWna7wCsi4AADhCQASEFi3wAjqDw4FqPJxmQpJMkSsw4BgAB3UhKD0y9koKwAkwgmzzL30KTJrhlAipKuBkovZL9H8hS3IBoGQZqzLiMO88cZIYHEfxurtwuiyAE47oesp%2BjcepyhWZJNuJwHSZBtHZzmwqAD45oPVt7ypom%2Fq5sn4F5p0nUFuat3KoIxepgDAgABhCQAsEDzRM4AY%2Bl0jAxJKjiAIimydJ4yaa1JgWVrEnAgB%2BH7kpJl4AG9AEbgKSCKIgBfUGpN9yHvfvC9YZ48OQ6R0rUfRzGJY9lK0oJoINY5yWgdBvmsDgBW7Cwe8YCgVViKzlOL19maof0imXk1tXTUCYI4F6KpWaSa0FhtfI%2FDcKth1d5OpdT2qXl3WbLNwxSU4btbp8sN4ZTAdAXlKzet%2B30qePntPKYLqyirgLBxzgKBTHQBg0EoaBKBAbPSYAfQb5%2Fdyk%2FeJ8X4%2Fa7Pi%2Br7L30Kvden8x4Lynr%2FWaHtX4H0oO%2FMygB0EFqGzWYJxLL0kZEFZ0LlOIVH2NWWkSx0hcgTLaRybhaRuBQiEDuDsVhD2oEIV2DVLqBHbHAQAGCAs0iG4e2MRSR9FmAKOoxYRQdGyFUBgK9wCgJygjfK4907y0VkEE%2BZ9kaX2vqwiygRty0OotQuAXgRTOn4qYCALpgCUH%2Br%2BEkZIKRUgzLSEY%2BQcwDWgFAccaRIh9EGBkGYJQ5jGJFEWYUpZGioN2IQTx58GQANoEAkBY0FFTSUXVFRytAjqPHMjGJUAvFJNkSkvKaSF6ZPWtkv%2BuTSpaObkECiMYqwbGiPEcCpwmL9EAJIg1CORZEQsUUogA5EGkcA4pcAfZ%2B0IpQIOaNY5hwjlHOAMcbhbxTujI%2BCc4AYxyZowBOj1bWTgIAAhAGj9B8CBIxTt0i5kiIkdIQyRjMXCHGdIldwFwJ3FnCB9TAghTgNrKo4xcwZByPkQZ0VELWjSIyXk%2FIna90AKIgYxZi%2FlOV1ZkbMoJ5HSEmE41zbn3MeaMGCrzyi92iJkY0uwBEDB6dFYcDYowyLXtlJAp9UlSXZVufOs185bnZdU38tT9ksrkey%2FOpSuXrV5RygVuzSorz4HXHANVn4kAgCAR%2BErfnNQBXmVx2ZhixCaPMDYIETa0U6k8pYVQumtEeVAf6rsxVso5TxQAuIRTWRqVC83LT63gAHrrlmkgYN61Wx7iQHuflp9w1Ctqf9OAABtSA%2F1n4AwgAAXU0Um5NaqQCqnQGkQt6BYE%2BhLUW8tlay0aq1RypAKQfWbzTRm%2F6EA0itszWkTNz9S1pALUWptO9AAJhOPV%2BhAYkkAHWlCdU7LzsoPEgW8Oab7fHvo%2FLt7aYZSS9VJWGgalKzVhgeKOs1n7TggDAZ%2BOAt0QG2b8m6%2BqXrhUdrMeYdRihVBOOFckAZO4dCqG0XscAQL1DSBi4Dnd7kFGtC6sZrKF3urgHu1Zm8%2FUyqDSGlK4atyRujbGrA8a%2BU1IGswFNd6Z0%2Bj7UOuApbq2SwgDR4tzb6N1sfvnRt46iBTtXVGRqQQ6bPrgI0Y1lxgktNiFFK1JjRiRF7EaUD5IkgSPg8kpDkqUPeq3hhnlWGj5ho%2FPhmNMriNwE%2BOgEgyNdMBvDbNGzxcHwOamrNO9cBn7I2fgZqN60CPrQvFgHzPKY0udPqRxNKbB3Fro1WmqNby05tKl50NuG1xRpMzyszGit7EHABRiA6bu2MeY1RkrzbSpsc1RxlKpWeMQBIHx0iFlWxa2Ewili2ZWnmwkzEE4IFciJAkbUNT4yMOadQ825zdmcNGfS4RrLpG9CiDMqEfI8TAwVkZIQvIxDDRmwCMoOAeApK6AMJeAAYsINcEdLtOlFih12%2FHMgJl6uSwDcR%2BheFgmyTwMQLkPMyDEAI9QGS8OSH4JY9FoKMlu2uHiGtyXBHqa2NueoUGCKqH4ZobRrQ8UtoyGIowBH9EZK%2BknMxgm8MyOEbMbtx5cG3fIqV01ZrK1bItTmOcaoM%2FvTPA5bYOFEjIf3Ix2ZuTgVGeppnddtOby%2Fjz%2Fml42f3jwwqhJRTEOR13WkrXeGVdHu2etQ8aultiGkXOe0KoYDqk1AwIAA
