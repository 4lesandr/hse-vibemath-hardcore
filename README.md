# Строгие границы констант энтропии 2D и 3D моделей твёрдых ядер (Lean 4 + Zero-Float C11/Python)

> - **2D Hard-Square ($\kappa_2$, OEIS A006506 / A085850):** сквозная формализация двусторонних асимптотических оценок в **чистом ядре Lean 4** (только `Init`, ноль Mathlib, ноль `sorry`, ноль `native_decide`) + zero-float проверка на Python `int`.
> - **3D Hard-Core / 3D $(0,1)$-RLL ($\kappa_3$, $C_3(1) = \log_2 \kappa_3$, OEIS A292702):** улучшение опубликованных строгих границ Nagy & Zeger (*IEEE Trans. Inf. Theory*, 2000) с обеих сторон (в $2{,}27\times$ и $2{,}37\times$ уже). Общие 3D-теоремы и корректность битового DP доказаны в **чистом ядре Lean 4** (Tier 1), а миллионные сертификаты проверены скомпилированным кодом (`native_decide` / `libhc3d.so` в Tier 2) и независимым zero-float верификатором на C11 `u128`.
> - **Методология:** открытый 14-раундовый эксперимент в формате **LLM-loop / LLM-arena** (доказатель без инструментов + 4 независимых слепых критика) с честным разграничением роли человека и LLM и реестром 16 реальных ошибок LLM (`E1–E16`).
> - **Статус открытых проблем:** замкнутые формы и алгебраичность $\kappa_2, \kappa_3$ остаются открытыми (Svoray, `arXiv:2608.28332`, 2026).

---

## Главные результаты

### 1. Улучшение строгих границ для 3D $(0,1)$-RLL ($C_3(1) = \log_2 \kappa_3$)

Предыдущие опубликованные строгие границы (Z. Nagy & K. Zeger, *IEEE Trans. Inf. Theory* **46**(3), 1030–1033, 2000):
$$0{,}522501741838 \le C_3(1) \le 0{,}526880847825 \qquad (\Delta C = 4{,}3791 \cdot 10^{-3};\; 1{,}436443992 \le \kappa_3 \le 1{,}440810747).$$

Мы воспроизвели верхнюю границу Nagy–Zeger на `Torus 4×6` ($C_3(1) \le 0{,}526880848$, совпадение до 10 знаков) и строго сузили интервал с обеих сторон:

| Пакет / Источник | Нижняя граница $C_3(1)$ | Верхняя граница $C_3(1)$ | Интервал по $\kappa_3$ | Ширина $\Delta C$ | Верификация и граница доверия |
|---|---|---|---|---|---|
| Nagy & Zeger (2000) | $0{,}522501741838$ | $0{,}526880847825$ | $[1{,}436443992,\; 1{,}440810747]$ | $4{,}3791\cdot 10^{-3}$ | Литература |
| `PureKernel3D` (тестовая) | $0{,}515201$ ($> 1/2$) | $0{,}591586$ | $[1{,}429193,\; 1{,}506903]$ | $7{,}64\cdot 10^{-2}$ | Pure Kernel Lean 4 (ноль `native_decide`) |
| **Torus 6×6 + Cyl 3×10** | **$197/377$** ($\approx 0{,}522546$) | **$932/1777$** ($\approx 0{,}524479$) | **$[1{,}436488798,\; 1{,}438414263]$** | **$1{,}933\cdot 10^{-3}$ ($2{,}27\times$)** | Tier 1 теория + Tier 2 `native_decide` + C11 `u128` |
| **Torus 6×6 + Cyl 3×12** | **$0{,}52263265$** ($>\frac{1963}{3756}$) | **$0{,}52447923$** | **$[1{,}436574338,\; 1{,}438414263]$** | **$1{,}847\cdot 10^{-3}$ ($2{,}37\times$)** | Независимый zero-float C11 `u128` + Python `int` |
| Liang (2025, `arXiv:2507.04007`) | $0{,}522577$ (нестрог.) | $0{,}522666$ (нестрог.) | $[1{,}436519,\; 1{,}436608]$ | — | Нестрогая экстраполяция тензорных сетей |

**Двухуровневая граница доверия в Lean 4 (`lean/HardCube3D/`):**
- **Tier 1 (Pure Lean 4 Kernel — `[propext, Classical.choice, Quot.sound]`, ноль `sorry`, ноль `native_decide`):** вся 3D-теория (`Grid3D.lean`, `Bounds3D.lean` — диагональные теоремы 3D-UB и 3D-LB для всех $N \ge N_0$), полное доказательство корректности алгоритма односайтового DP (`BitmaskDP.lean`: `checkUpperCertDP_sound`, `checkLowerCertDP_sound`), точные значения OEIS A292702 $G(1,1,1)=2\dots G(3,3,3)=70\,633$ и тестовая чисто ядерная 3D-оценка (`PureKernel3D.lean`, подтверждающая исполнимость цепочки в ядре).
- **Tier 2 (`Main3D.lean` — `native_decide` / `Lean.ofReduceBool`):** вычисление миллионных сертификатов (`Torus 6×6`: $2\,406\,862$ состояний, $9\,702$ орбит; `Open 5×5 / 5×3 + Cyl 3×10`) скомпилированным кодом `libhc3d.so`. Поскольку `native_decide` обходит ядро Lean, переход к исполняемому коду валидируется независимым zero-float верификатором на C11 `u128` (`src/verify_3d_exact.c`) и 5 негативными контролями (`NC12–NC16`).

### 2. Pure-Kernel Lean 4 формализация 2D Hard-Square $\kappa_2$

Напрямую от первопринципного `F m n` в [`lean/HardSquare/Main.lean`](lean/HardSquare/Main.lean) (**только `Init`, ноль Mathlib, ноль `sorry`, ноль `native_decide`**):
- **Ядро Lean 4 (Open $(11, 13)$ + Periodic $16$):** $1{,}50304808247377 \le F(N, N)^{1/N^2} \le 1{,}503048147378$ ($\forall N \ge N_0$, ширина $6{,}49\cdot 10^{-8}$, 7 точных цифр при отсечении и округлении) + формальные опровержения $3/2, 5^{1/4}, \varphi, 493/328$.
- **Zero-float Python `int` (Open $(13, 15)$ + Periodic $22$, $39\,603$ состояний):** $1{,}50304808247524 \le \kappa_2 \le 1{,}503048082959$ (ширина $4{,}84\cdot 10^{-10}$, 10 цифр при отсечении / 9 при округлении; 11 негативных контролей `NC1–NC11`).

### 3. Протокол LLM-loop и реестр 16 ошибок LLM

Основной объём генерации рассуждений, 9 467 строк Lean 4 и кода C11/Python выполнен 14-раундовым **LLM-loop** в формате *LLM-arena* (доказатель без инструментов + 4 слепых критика в Раундах 7, 10, 12, 14). Роль человека — постановка задачи, архитектура контура верификации («LLM-loop + база Lean 4 + независимый zero-float аудит») и контроль границ доверия. Все 16 задокументированных ошибок LLM (`E1–E16`) с минимальными контрпримерами разобраны в [`errors.md`](errors.md).

---

## Структура репозитория

| Раздел | Файлы |
|---|---|
| **Статья** | [`preprint.pdf`](preprint.pdf), [`preprint.tex`](preprint.tex), [`IEEEtran.cls`](IEEEtran.cls), [`references.bib`](references.bib) |
| **Пререгистрация и статус** | [`stage0_preregistration.md`](stage0_preregistration.md), [`stage0_preregistration_3d.md`](stage0_preregistration_3d.md), [`claims.csv`](claims.csv) (`C1–C27`) |
| **Формальные доказательства (Lean 4)** | [`lean/HardSquare/`](lean/HardSquare/) (2D Pure Kernel), [`lean/HardCube3D/`](lean/HardCube3D/) (3D Tier 1 + Tier 2) |
| **Zero-float чекеры и синтез** | [`src/reproduce.py`](src/reproduce.py), [`src/verify_independent.py`](src/verify_independent.py) (`NC1–NC11`), [`src/verify_3d_independent.py`](src/verify_3d_independent.py) + [`src/verify_3d_exact.c`](src/verify_3d_exact.c) (`NC12–NC16`), [`src/synth_3d_certs.c`](src/synth_3d_certs.c) |
| **Сертификаты и графики** | [`certificates/`](certificates/), [`certificates_3d/`](certificates_3d/), [`data/`](data/) |
| **Логи LLM-loop и разбор** | [`log/raw/`](log/raw/) (Раунды 1–14 дословно), [`log/annotated.md`](log/annotated.md), [`errors.md`](errors.md), [`qa_defense.md`](qa_defense.md) |

---

## Воспроизведение

```bash
# Синтез и zero-float проверка всех 2D и 14 3D-сертификатов + графики + NC1-NC16 (без Lean):
python3 src/reproduce.py --no-lean

# Полная проверка вместе с Lean 4.20+ (2D Pure Kernel + 3D Tier 1 + Tier 2):
python3 src/reproduce.py --lean /path/to/lean

# Быстрая проверка существующих сертификатов (12 постоянных 3D + все 2D + NC1-NC16):
python3 src/verify_independent.py && python3 src/verify_3d_independent.py
```
