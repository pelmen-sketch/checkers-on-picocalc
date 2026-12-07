# Russian Checkers for PicoCalc

Implementation of classic Russian Checkers for the **PicoCalc** handheld running **PicoMite 7.0** firmware. The project includes two versions of the game AI and training scripts.

## Requirements & Setup
* **Hardware:** PicoCalc (RP2040 or RP2350 depending on the version).
* **Firmware:** PicoMite 7.0.
* **Important:** Before running the game, make sure to enable compilation in MMBasic by running the following command:
  ```basic
  OPTION COMPILE ON
  ```

## Versions
1. **Classic Version:** Uses traditional search algorithms. Built for RP2350, though it should also run smoothly on the **RP2040** if you lower the `MAX_STK` and `TT_MASK` constants in the code to save RAM.
2. **Neural Network Evaluation Version:** Uses a neural network for board evaluation. Requires the extra memory and processing power of the **RP2350**.

## Trainer Scripts (Python)
The repository also includes the Python training scripts used to generate the neural network weights. They are provided just in case and for anyone interested in experimenting with the AI.

## Exiting the Game (Important!)
Pressing **ESC** exits the game and runs my custom shell (`explorer`). Before running the code on your device, **be sure to change the program name in the exit routine to your own file manager** (or remove the `RUN` command to return to the standard command prompt).



# Русские шашки для PicoCalc

Реализация классических русских шашек для портативного компьютера **PicoCalc** на прошивке **PicoMite 7.0**. В репозитории представлены две версии искусственного интеллекта и скрипты для обучения.

## Требования и настройка
* **Железо:** PicoCalc (RP2040 или RP2350 в зависимости от версии).
* **Прошивка:** PicoMite 7.0.
* **Важно:** Перед запуском игры обязательно включите компиляцию в MMBasic, выполнив команду:
  ```basic
  OPTION COMPILE ON
  ```

## Версии игры
1. **Классическая версия:** Использует классические алгоритмы перебора. Предположительно, после уменьшения констант `MAX_STK` и `TT_MASK` в коде (для экономии оперативной памяти) без проблем запустится даже на **RP2040**.
2. **Версия с нейросетевой оценкой:** Использует нейросеть для оценки позиции на доске. Для работы требуется **RP2350**.

## Скрипты тренера (Python)
Файлы тренера на Python для обучения нейросети приложены на всякий случай и для ваших собственных экспериментов.

## Выход из программы (Важно!)
По нажатию клавиши **ESC** программы выходят в мою программу-оболочку `explorer`. Перед запуском на своем устройстве **обязательно исправьте имя вызываемого файла в коде выхода на ваш файл-менеджер** (или уберите вызов, чтобы выходить в стандартную консоль).

