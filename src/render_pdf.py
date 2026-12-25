#!/usr/bin/env python3
"""
Render clean, simplified 4-page IEEEtran-style PDF
(/root/HSE_MS/creative/vibemath/preprint.pdf)
mirroring preprint.tex with gridded IEEE tables (l||c|c|...) and zero overflow.
"""

from __future__ import annotations

import base64
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def img_b64(path: Path) -> str:
    return "data:image/png;base64," + base64.b64encode(path.read_bytes()).decode("ascii")


def build_html() -> str:
    fig1 = img_b64(DATA / "fig1_convergence.png")
    fig3 = img_b64(DATA / "fig3_3d_record.png")

    html = """<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="utf-8">
<title>Строгие границы констант энтропии 2D и 3D моделей твёрдых ядер</title>
<style>
  @page {
    size: A4;
    margin: 14.0mm 14.5mm 15.0mm 14.5mm;
    @bottom-center {
      content: counter(page);
      font-family: "Liberation Serif", "Nimbus Roman", "DejaVu Serif", serif;
      font-size: 8.5pt;
      color: #222;
    }
  }
  @page :first { @bottom-center { content: none; } }
  * { box-sizing: border-box; }
  body {
    font-family: "Liberation Serif", "Nimbus Roman", "Times New Roman", "DejaVu Serif", serif;
    font-size: 9.0pt;
    line-height: 1.22;
    color: #000;
    margin: 0;
    padding: 0;
    text-align: justify;
    hyphens: auto;
  }
  .two-col {
    column-count: 2;
    column-gap: 5.5mm;
    column-fill: balance;
  }
  .page-break { page-break-before: always; break-before: page; }

  header.title-block {
    text-align: center;
    margin: 0 0 10pt 0;
    padding: 0 8pt;
  }
  header.title-block h1 {
    font-size: 18pt;
    line-height: 1.18;
    font-weight: 400;
    margin: 0 0 8pt 0;
  }
  header.title-block .author-name { font-size: 10.6pt; margin: 0 0 2pt 0; }
  header.title-block .author-affil { font-size: 9.0pt; font-style: italic; line-height: 1.26; }
  header.title-block .author-email { font-size: 8.5pt; margin-top: 1.5pt; }

  .abstract-block, .keywords-block {
    font-size: 8.2pt;
    line-height: 1.19;
    font-weight: 700;
    text-indent: 1em;
    text-align: justify;
  }
  .abstract-block { margin: 0 0 5pt 0; }
  .keywords-block { margin: 0 0 8pt 0; }
  .lead { font-style: italic; font-weight: 700; }

  h2 {
    font-size: 9.3pt;
    font-weight: 400;
    font-variant: small-caps;
    text-transform: uppercase;
    letter-spacing: 0.35pt;
    text-align: center;
    margin: 9pt 0 4pt 0;
    break-after: avoid;
  }
  h3 {
    font-size: 8.9pt;
    font-weight: 400;
    font-style: italic;
    text-align: left;
    margin: 6.5pt 0 2.5pt 0;
    break-after: avoid;
  }
  p { margin: 0 0 3.5pt 0; text-indent: 1em; }
  p.noindent { text-indent: 0; }
  ul, ol { margin: 2pt 0 4pt 0; padding-left: 13pt; }
  li { margin-bottom: 2pt; text-align: justify; }

  .env { margin: 4pt 0; text-indent: 1em; break-inside: avoid; }
  .env-head { font-weight: 700; }

  .eq-block {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin: 3.5pt 0;
    font-size: 8.6pt;
    line-height: 1.24;
    break-inside: avoid;
  }
  .eq-block .eq-body { flex: 1; text-align: center; }
  .eq-block .eq-num { font-size: 8.3pt; min-width: 18pt; text-align: right; }

  code { font-family: "Liberation Mono", "DejaVu Sans Mono", monospace; font-size: 7.6pt; }
  .math-keep { text-transform: none; }
  .boxop { font-size: 0.78em; vertical-align: 0.04em; }

  .float-top { margin: 0 0 8pt 0; break-inside: avoid; }
  .float-mid { margin: 6pt 0 8pt 0; break-inside: avoid; }
  .table-cap { text-align: center; margin: 0 0 3.5pt 0; line-height: 1.16; }
  .table-cap .cap-num { display: block; font-size: 7.9pt; text-transform: uppercase; letter-spacing: 0.4pt; }
  .table-cap .cap-title { display: block; font-size: 7.5pt; text-transform: uppercase; letter-spacing: 0.2pt; }

  table.ieee {
    width: 100%;
    border-collapse: collapse;
    font-size: 7.4pt;
    line-height: 1.18;
    border-top: 0.7pt solid #000;
    border-bottom: 0.7pt solid #000;
  }
  table.ieee th, table.ieee td {
    padding: 2.4pt 3.8pt;
    border-bottom: 0.5pt solid #000;
    border-right: 0.5pt solid #000;
    vertical-align: middle;
  }
  table.ieee th:last-child, table.ieee td:last-child { border-right: none; }
  table.ieee th { font-weight: 700; text-align: center; border-bottom: 0.7pt solid #000; }
  table.ieee th.stub, table.ieee td.stub { text-align: left; border-right: 2.0pt double #000; }
  table.ieee td.c { text-align: center; }
  table.ieee td.l { text-align: left; vertical-align: top; }

  figure { margin: 0; text-align: center; }
  figure img { width: 81%; max-width: 81%; height: auto; display: block; margin: 0 auto; }
  figcaption { font-size: 7.7pt; line-height: 1.18; text-align: justify; margin: 2.5pt auto 0 auto; width: 91%; }

  .refs {
    list-style: none;
    padding: 0;
    margin: 2pt 0 0 0;
    font-size: 7.0pt;
    line-height: 1.12;
    text-align: left;
    hyphens: none;
  }
  .refs li { padding-left: 16pt; text-indent: -16pt; margin-bottom: 1.1pt; text-align: left; break-inside: avoid; }
  .refs .rnum { display: inline-block; width: 16pt; text-indent: 0; }
</style>
</head>
<body>

<header class="title-block">
  <h1>Строгие границы констант энтропии 2D и 3D моделей твёрдых ядер: верификация в Lean 4, zero-float сертификаты и анализ ошибок LLM</h1>
  <div class="author-name">Александр Сивошенко<sup>*</sup></div>
  <div class="author-affil">
    <sup>*</sup>НИУ ВШЭ — Санкт-Петербург, Санкт-Петербург, Россия<br>
    Курс «Математическая статистика» (П.1.3 <i>Vibemathing</i>), преподаватель: К.&thinsp;К.&nbsp;Семёнов
  </div>
  <div class="author-email">Email: Sivoshenko.bal@gmail.com</div>
</header>

<div class="two-col">
  <div class="abstract-block">
    <span class="lead">Аннотация—</span>Константы энтропии моделей твёрдых ядер на решётках ℤ² и ℤ³ — <i>κ</i><sub>2</sub> = lim<sub><i>N</i>→∞</sub> <i>F</i>(<i>N</i>,<i>N</i>)<sup>1/<i>N</i>²</sup> и <i>κ</i><sub>3</sub> = lim<sub><i>N</i>→∞</sub> <i>G</i>(<i>N</i>,<i>N</i>,<i>N</i>)<sup>1/<i>N</i>³</sup> (или пропускная способность 3D (0,1)-RLL канала <i>C</i><sub>3</sub>(1) = log<sub>2</sub> <i>κ</i><sub>3</sub>) — задают удельные нормирующие константы гиббсовских марковских случайных полей независимых множеств при активности <i>z</i> = 1. Замкнутые формулы и алгебраичность <i>κ</i><sub>2</sub>, <i>κ</i><sub>3</sub> остаются открытыми. Мы формулируем всю теорию в натуральных числах ℕ без вещественного анализа и получаем два результата. В 2D впервые построена сквозная формализация двусторонних асимптотических оценок на <i>κ</i><sub>2</sub> в чистом ядре Lean 4.20.0 (без Mathlib, <code>sorry</code> и <code>native_decide</code>): 1,50304808247377 ≤ <i>F</i>(<i>N</i>,<i>N</i>)<sup>1/<i>N</i>²</sup> ≤ 1,503048147378 для всех <i>N</i> ≥ <i>N</i><sub>0</sub> (7 точных цифр; zero-float Python <code>int</code> сужает ширину до 4,84&middot;10<sup>−10</sup>). В 3D мы улучшаем с обеих сторон опубликованные строгие границы Nagy и Zeger (2000: 0,52250174 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,52688085, ширина 4,38&middot;10<sup>−3</sup>): общие 3D-теоремы, корректность битового DP и базовая оценка 0,5152 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,5916 доказаны в чистом ядре Lean 4, а миллионные сертификаты (<code>Torus 6×6</code> и гибридный слой) дают 197/377 ≈ 0,522546 ≤ <i>C</i><sub>3</sub>(1) ≤ 932/1777 ≈ 0,524479 (ширина 1,933&middot;10<sup>−3</sup>, в 2,27× уже; через <code>native_decide</code> и независимый zero-float верификатор C11 <code>u128</code>) и 0,522633 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,524479 (в 2,37× уже в C11 <code>u128</code>). Отдельно разобраны 16 ошибок LLM (E1–E16) из 14-раундового протокола <i>Vibemathing</i> и 16 негативных контролей (NC1–NC16).
  </div>

  <div class="keywords-block">
    <span class="lead">Ключевые слова—</span>модель твёрдых ядер, 3D (0,1)-RLL, константа энтропии, трансфер-матрица, Lean 4, Vibemathing.
  </div>

  <h2>I. Введение</h2>

  <p>Решёточная модель твёрдых ядер (hard-core model) при активности <i>z</i> = 1 задаёт равномерное распределение на независимых множествах вершин решётки <i>P</i><sub><i>N</i></sub><sup>□<i>d</i></sup> — конфигурациях {0,1} без двух смежных единиц. В статистике это простейшее гиббсовское марковское случайное поле (MRF) с жёстким парным отталкиванием, где ln <i>κ</i><sub><i>d</i></sub> — удельная логарифмическая статсумма (нормирующая константа правдоподобия на узел). В теории информации величина <i>C</i><sub><i>d</i></sub>(1) = log<sub>2</sub> <i>κ</i><sub><i>d</i></sub> совпадает с пропускной способностью <i>d</i>-мерного (0,1)-RLL канала хранения данных [13].</p>

  <p>Замкнутые выражения и алгебраичность <i>κ</i><sub>2</sub>, <i>κ</i><sub>3</sub> не известны [8]. При этом для <i>κ</i><sub>2</sub> ранее существовали точные численные оценки [1], [7], но не было сквозной формальной верификации в Lean 4. Для трёхмерной ёмкости <i>C</i><sub>3</sub>(1) опубликованные строгие границы Nagy и Zeger [13] (2000) оставались самыми узкими на протяжении 26 лет: в ℤ³ точка <i>z</i> = 1 близка к критической точке фазового перехода (<i>z</i><sub><i>c</i></sub>(ℤ³) ≈ 1,056 против <i>z</i><sub><i>c</i></sub>(ℤ²) ≈ 3,796), что резко усиливает конечномерные эффекты.</p>

  <p>Основные результаты работы:</p>
  <ul>
    <li><b>2D в чистом ядре Lean 4:</b> полностью автономная формализация (без Mathlib, <code>sorry</code> и <code>native_decide</code>) двусторонних оценок на <i>κ</i><sub>2</sub> с 7 точными цифрами и zero-float расчёт на Python <code>int</code> до ширины 4,84&middot;10<sup>−10</sup>.</li>
    <li><b>Улучшение строгих 3D-границ с обеих сторон:</b> за счёт гибридной слоевой нижней оценки, побитового DP и симметрийного сжатия тора <i>C</i><sub>6</sub>□<i>C</i><sub>6</sub> (2&thinsp;406&thinsp;862 → 9&thinsp;702 орбит) интервал Nagy–Zeger [13] сужен в 2,27× в пакете Lean 4 (Tier 2) и в 2,37× в независимом zero-float верификаторе C11 <code>u128</code>.</li>
    <li><b>Прозрачная граница доверия:</b> чётко разделены доказательства в чистом ядре Lean 4 (Tier 1) и вычисления миллионных сертификатов через скомпилированный код <code>native_decide</code> / C11 <code>u128</code> (Tier 2).</li>
    <li><b>Анализ 14 раундов LLM:</b> задокументированы 16 конкретных ошибок LLM (E1–E16) с минимальными контрпримерами; разбор ошибки <b>E4</b> подсказал гибридную схему, ключевую для 3D.</li>
  </ul>

  <h2>II. Постановка задачи и обзор литературы</h2>

  <div class="env">
    <span class="env-head">Определение 1:</span>
    Обозначим через <i>F</i>(<i>m</i>, <i>n</i>) := |<i>I</i>(<i>P</i><sub><i>m</i></sub> □ <i>P</i><sub><i>n</i></sub>)| и <i>G</i>(<i>a</i>, <i>b</i>, <i>c</i>) := |<i>I</i>(<i>P</i><sub><i>a</i></sub> □ <i>P</i><sub><i>b</i></sub> □ <i>P</i><sub><i>c</i></sub>)| числа независимых множеств на 2D- и 3D-решётках [10], [15]. Для <i>m</i> ≥ 2 положим <i>C</i><sub>2</sub> := <i>K</i><sub>2</sub> и введём цилиндрические и тороидальные статсуммы <i>Z</i><sup>cyl</sup>(<i>m</i>, <i>n</i>) := |<i>I</i>(<i>C</i><sub><i>m</i></sub> □ <i>P</i><sub><i>n</i></sub>)|, <i>G</i><sup>cyl₂</sup>(<i>a</i>, <i>b</i>, <i>c</i>) := |<i>I</i>(<i>P</i><sub><i>a</i></sub> □ <i>C</i><sub><i>b</i></sub> □ <i>P</i><sub><i>c</i></sub>)| и <i>G</i><sup>tor₁₂</sup>(<i>a</i>, <i>b</i>, <i>c</i>) := |<i>I</i>(<i>C</i><sub><i>a</i></sub> □ <i>C</i><sub><i>b</i></sub> □ <i>P</i><sub><i>c</i></sub>)|. Определим пределы (их существование следует из субаддитивности [5]):
  </div>

  <div class="eq-block">
    <div class="eq-body"><i>κ</i><sub>2</sub> := lim<sub><i>N</i>→∞</sub> <i>F</i>(<i>N</i>,<i>N</i>)<sup>1/<i>N</i>²</sup>,<br><i>κ</i><sub>3</sub> := lim<sub><i>N</i>→∞</sub> <i>G</i>(<i>N</i>,<i>N</i>,<i>N</i>)<sup>1/<i>N</i>³</sup>, &nbsp; <i>C</i><sub>3</sub>(1) := log<sub>2</sub> <i>κ</i><sub>3</sub>.</div>
    <div class="eq-num">(1)</div>
  </div>

  <h3>A. Известные результаты в 2D и 3D</h3>

  <p>В отличие от точно решённой модели жёстких шестиугольников [2], [3], для <i>κ</i><sub>2</sub> и <i>κ</i><sub>3</sub> точные формулы не известны [8]. В <b>2D</b> классическая строгая граница Calkin–Wilf [1] (1998) дала <i>κ</i><sub>2</sub> ∈ [1,503047782,&nbsp;1,5035148] (см. также [5], [6], [9]); Baxter [4] получил 43 нестрогих знака методом CTM; наиболее точные строгие вычислительные границы (25 знаков, OEIS A085850 [11]) получил Liang [7].</p>

  <p>В <b>3D</b> самые узкие опубликованные строгие границы принадлежат Nagy и Zeger [13] (2000):</p>

  <div class="eq-block">
    <div class="eq-body">0,522501741838 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,526880847825</div>
    <div class="eq-num">(2)</div>
  </div>

  <p class="noindent">(1,436443992 ≤ <i>κ</i><sub>3</sub> ≤ 1,440810747, ширина Δ<i>C</i> = 4,3791&middot;10<sup>−3</sup>). Позднее Sabato и Molkaraie [14] (2012) исследовали нестрогие эвристики GBP, а Liang [7] (2025) привёл нестрогую численную экстраполяцию тензорных сетей 1,4365186 &lt; <i>κ</i><sub>3</sub> &lt; 1,4366079 (0,522577 &lt; <i>C</i><sub>3</sub>(1) &lt; 0,522666), которая хорошо согласуется с нашими строгими границами, но сама не является строгим доказательством.</p>

  <h2>III. Методы</h2>

  <h3>A. Элементарные оценки в чистом ℕ</h3>

  <p>Чтобы обойтись без вещественного анализа и спектральной теоремы, все оценки доказаны в ℕ без усечённого вычитания. Из 2<i>ab</i> ≤ <i>a</i>² + <i>b</i>² выводятся Коши–Шварц, субмультипликативность Фробениуса и для симметричной <i>A</i> ∈ ℕ<sup><i>d</i>×<i>d</i></sup> (<i>d</i>, <i>p</i>, <i>k</i> ≥ 1): <b>1</b><sup>⊤</sup><i>A</i><sup>2<i>pk</i></sup><b>1</b> ≤ <i>d</i>&middot;(Tr(<i>A</i><sup>2<i>p</i></sup>))<sup><i>k</i></sup>. Отсюда получаются тороидальная верхняя и слоевая нижняя оценки для 3D (и аналогичные для 2D):</p>

  <div class="eq-block">
    <div class="eq-body"><i>G</i>(2<i>pk</i>, 2<i>qℓ</i>, <i>c</i>) ≤ <i>G</i>(1, 2<i>qℓ</i>, <i>c</i>)&middot;<i>G</i><sup>cyl₁</sup>(2<i>p</i>, 1, <i>c</i>)<sup><i>k</i></sup>&middot;<i>G</i><sup>tor₁₂</sup>(2<i>p</i>, 2<i>q</i>, <i>c</i>)<sup><i>kℓ</i></sup>,</div>
    <div class="eq-num">(3)</div>
  </div>
  <div class="eq-block">
    <div class="eq-body"><i>G</i>(<i>a</i>, <i>b</i>, 2<i>r</i>+3)<sup><i>q</i></sup> ≤ <i>G</i>(<i>a</i>, <i>b</i>, 2<i>r</i>+1)<sup><i>q</i></sup>&middot;<i>G</i>(<i>a</i>, <i>b</i>, 2<i>r</i>+1+2<i>q</i>).</div>
    <div class="eq-num">(4)</div>
  </div>

  <h3>B. Диагональные теоремы 2D и 3D</h3>

  <div class="env">
    <span class="env-head">Теорема 1 (2D-границы, <code>HardSquare/Bounds.lean</code>):</span>
    Если для нечётной открытой пары (<i>m</i>, <i>m</i>+2) даны целочисленные сертификаты Коллатца–Виландта с <i>A</i>²<i>Q</i><sub>lo</sub><i>P</i><sub>up</sub> &lt; <i>B</i>²<i>P</i><sub>lo</sub><i>Q</i><sub>up</sub>, то ∃ <i>N</i><sub>0</sub> ∀ <i>N</i> ≥ <i>N</i><sub>0</sub>: <i>A</i><sup><i>N</i>²</sup> ≤ <i>B</i><sup><i>N</i>²</sup><i>F</i>(<i>N</i>, <i>N</i>). Для чётного цикла 2<i>p</i> при <i>Q</i><i>T</i><sub>2<i>p</i></sub><sup>per</sup><i>v</i> ≤ <i>P</i><i>v</i> и <i>B</i><sup>2<i>p</i></sup><i>P</i> &lt; <i>A</i><sup>2<i>p</i></sup><i>Q</i>: ∃ <i>N</i><sub>0</sub> ∀ <i>N</i> ≥ <i>N</i><sub>0</sub>: <i>B</i><sup><i>N</i>²</sup><i>F</i>(<i>N</i>, <i>N</i>) ≤ <i>A</i><sup><i>N</i>²</sup>.
  </div>

  <div class="env">
    <span class="env-head">Теорема 2 (3D верхняя граница, <code>diagonal_upper_bound_3d_nat</code>):</span>
    Пусть <i>p</i>, <i>q</i> ≥ 1, вектор <i>v</i> ≥ <i>v</i><sub>min</sub> ≥ 1 на срезах тора <i>C</i><sub>2<i>p</i></sub>□<i>C</i><sub>2<i>q</i></sub> (∑<i>v</i> ≤ <i>S</i><sub><i>v</i></sub>) удовлетворяет <i>Q</i><i>T</i><sub>2<i>p</i>,2<i>q</i></sub><sup>tor</sup><i>v</i> ≤ <i>P</i><i>v</i> и <i>P</i><i>B</i><sup>4<i>pq</i></sup> &lt; <i>Q</i><i>A</i><sup>4<i>pq</i></sup>. Тогда ∃ <i>N</i><sub>0</sub> ∀ <i>N</i> ≥ <i>N</i><sub>0</sub>:
  </div>

  <div class="eq-block">
    <div class="eq-body"><i>B</i><sup><i>N</i>³</sup> &middot; <i>G</i>(<i>N</i>, <i>N</i>, <i>N</i>) ≤ <i>A</i><sup><i>N</i>³</sup>.</div>
    <div class="eq-num">(5)</div>
  </div>

  <p>Для нижней 3D-границы чисто периодическое отношение (<code>Torus 6×6 / Torus 4×8</code>) падает до <i>C</i><sub>3</sub>(1) ≥ 0,5067, а чисто открытое двойное отношение нестрогое из-за лог-выпуклости знаменателя. Поэтому мы используем <i>гибридный 3D-слой</i>: открытые нечётные полосы в числителе и периодический чётный цилиндр в знаменателе.</p>

  <div class="env">
    <span class="env-head">Теорема 3 (3D нижняя граница, <code>diagonal_lower_bound_3d_nat</code>):</span>
    Пусть <i>a</i><sub>0</sub>=2<i>r</i>+1, <i>a</i><sub>1</sub>=2<i>r</i>+3, <i>b</i><sub>0</sub>=2<i>s</i>+1, <i>b</i><sub>1</sub>=2<i>s</i>+3, <i>p</i> ≥ 1, и даны три положительных сертификата Коллатца–Виландта: нижний (<i>P</i><sub>hi</sub>, <i>Q</i><sub>hi</sub>) на открытом слое (<i>a</i><sub>1</sub>, <i>b</i><sub>1</sub>), верхний (<i>P</i><sub>lo</sub>, <i>Q</i><sub>lo</sub>) на (<i>a</i><sub>1</sub>, <i>b</i><sub>0</sub>) и верхний (<i>P</i><sub>den</sub>, <i>Q</i><sub>den</sub>) на цилиндре <i>P</i><sub><i>a</i>₀</sub>□<i>C</i><sub>2<i>p</i></sub>. Если
  </div>

  <div class="eq-block">
    <div class="eq-body"><i>A</i><sup>4<i>p</i></sup><i>Q</i><sub>hi</sub><sup><i>p</i></sup><i>P</i><sub>lo</sub><sup><i>p</i></sup><i>P</i><sub>den</sub> &lt; <i>B</i><sup>4<i>p</i></sup><i>P</i><sub>hi</sub><sup><i>p</i></sup><i>Q</i><sub>lo</sub><sup><i>p</i></sup><i>Q</i><sub>den</sub>,</div>
    <div class="eq-num">(6)</div>
  </div>

  <p class="noindent">то ∃ <i>N</i><sub>0</sub> ∀ <i>N</i> ≥ <i>N</i><sub>0</sub>: <i>A</i><sup><i>N</i>³</sup> ≤ <i>B</i><sup><i>N</i>³</sup>&middot;<i>G</i>(<i>N</i>, <i>N</i>, <i>N</i>). Выбор <i>q</i><sub>2</sub> := ⌊(<i>N</i> − <i>b</i><sub>0</sub> − 2<i>p</i>)/2⌋ и <i>k</i><sub>2</sub> := ⌈(<i>b</i><sub>0</sub>+2<i>q</i><sub>2</sub>)/(2<i>p</i>)⌉ гарантирует <i>b</i><sub>0</sub>+2<i>q</i><sub>2</sub> ≤ 2<i>pk</i><sub>2</sub> ≤ <i>N</i> при всех остатках <i>N</i> mod 2<i>p</i>, устраняя смену знака показателя (ошибка <b>E12</b>). Подчеркнём, что теоремы в Lean 4 доказывают именно конечные асимптотические неравенства (оценки на liminf/limsup), а существование самого предела опирается на классическую субаддитивность [5].</p>

  <h3>C. Односайтовый битовый DP и Лемма Поднятия</h3>

  <p>Для тора <i>C</i><sub>6</sub>□<i>C</i><sub>6</sub> пространство срезов содержит |<i>S</i>| = 2&thinsp;406&thinsp;862 состояний, но группа симметрий <i>D</i><sub>6</sub> × <i>D</i><sub>6</sub> × ℤ<sub>2</sub> сжимает вектор <i>v</i> до 9&thinsp;702 орбит (в 248,1×). Чтобы избежать ошибочного применения оценки к несимметричной фактор-матрице (ошибка <b>E14</b>), вектор поднимается на полное пространство состояний с весами <i>S</i><sub><i>v</i></sub> = ∑|<i>O</i><sub><i>i</i></sub>|<i>ṽ</i><sub><i>i</i></sub>, а умножение <i>Tv</i> выполняется линейным односайтовым битовым DP (<code>runDP</code>) без хэш-таблиц. В <code>BitmaskDP.lean</code> в чистом ядре Lean 4 доказано (<code>checkUpperCertDP_sound</code> / <code>checkLowerCertDP_sound</code>), что успешный возврат <code>runDP</code> логически влечёт предпосылки Теорем 2 и 3 на полном пространстве состояний.</p>
</div>

<!-- ==================== PAGE 2 BOTTOM: TABLE I + FIG 1 ==================== -->
<div class="float-mid">
  <div class="table-cap">
    <span class="cap-num">Таблица I</span>
    <span class="cap-title">Фаза 1 (2D): строгие двусторонние оценки константы жёстких квадратов <span class="math-keep"><i>κ</i><sub>2</sub></span></span>
  </div>
  <table class="ieee">
    <thead>
      <tr>
        <th class="stub">Метод / Источник</th>
        <th>Нижняя граница</th>
        <th>Верхняя граница</th>
        <th>Ширина</th>
        <th>Цифр (отс. / окр.)</th>
        <th>Верификация</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <td class="stub">Calkin–Wilf (1998) [1]</td>
        <td class="c">1,503047782</td>
        <td class="c">1,5035148</td>
        <td class="c">4,67&middot;10<sup>−4</sup></td>
        <td class="c">5 / 4</td>
        <td class="c">Литература</td>
      </tr>
      <tr>
        <td class="stub"><b>Lean 4 (2<i>p</i>=16, откр. 11/13)</b></td>
        <td class="c"><b>1,50304808247377</b></td>
        <td class="c"><b>1,503048147378</b></td>
        <td class="c"><b>6,49&middot;10<sup>−8</sup></b></td>
        <td class="c"><b>7 / 7</b></td>
        <td class="c"><b>Pure Kernel Lean 4</b></td>
      </tr>
      <tr>
        <td class="stub"><b>Python <code>int</code> (2<i>p</i>=22)</b></td>
        <td class="c"><b>1,50304808247524</b></td>
        <td class="c"><b>1,503048082959</b></td>
        <td class="c"><b>4,84&middot;10<sup>−10</sup></b></td>
        <td class="c"><b>10 / 9</b></td>
        <td class="c"><b>Zero-float Python <code>int</code></b></td>
      </tr>
      <tr>
        <td class="stub">Baxter (1999) [4] (CTM)</td>
        <td class="c" colspan="2">1,50304808247533226432&hellip;</td>
        <td class="c">—</td>
        <td class="c">43 (эвристика)</td>
        <td class="c">Нестрогая оценка</td>
      </tr>
    </tbody>
  </table>
</div>

<div class="float-mid">
  <figure>
    <img src="__FIG1__" alt="2D convergence">
    <figcaption>Рис. 1. 2D-сходимость: (a) сходимость строгих границ на <i>κ</i><sub>2</sub> против Calkin–Wilf (1998); (b) Парето-фронт «точность vs число орбит» — открытая нижняя оценка (11,13) (449 орбит, −1,56&middot;10<sup>−12</sup>) в 56&thinsp;000× точнее периодической пары (18,20) (664 орбиты).</figcaption>
  </figure>
</div>

<div class="page-break"></div>
<div class="float-top">
  <div class="table-cap">
    <span class="cap-num">Таблица II</span>
    <span class="cap-title">Фаза 2 (3D): строгие оценки ёмкости 3D (0,1)-RLL <span class="math-keep"><i>C</i><sub>3</sub>(1) = log<sub>2</sub> <i>κ</i><sub>3</sub></span></span>
  </div>
  <table class="ieee">
    <thead>
      <tr>
        <th class="stub">Источник / Пакет</th>
        <th>Нижняя <span class="math-keep"><i>C</i><sub>3</sub>(1)</span></th>
        <th>Верхняя <span class="math-keep"><i>C</i><sub>3</sub>(1)</span></th>
        <th>Интервал <span class="math-keep"><i>κ</i><sub>3</sub></span></th>
        <th>Ширина Δ<i>C</i></th>
        <th>Верификация</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <td class="stub">Nagy–Zeger (2000) [13]</td>
        <td class="c">0,522501741838</td>
        <td class="c">0,526880847825</td>
        <td class="c">[1,436443992,&nbsp;1,440810747]</td>
        <td class="c">4,3791&middot;10<sup>−3</sup></td>
        <td class="c">Литература</td>
      </tr>
      <tr>
        <td class="stub">Воспроизведение <code>Torus 4×6</code></td>
        <td class="c">—</td>
        <td class="c">0,526880847954</td>
        <td class="c">≤ 1,440810748</td>
        <td class="c">—</td>
        <td class="c">Lean 4 T2 + C11</td>
      </tr>
      <tr>
        <td class="stub">Pure-Kernel 3D (<code>PureKernel3D</code>)</td>
        <td class="c">0,515201 (&gt;1/2)</td>
        <td class="c">0,591586</td>
        <td class="c">[1,429193,&nbsp;1,506903]</td>
        <td class="c">7,64&middot;10<sup>−2</sup></td>
        <td class="c">Pure Kernel Lean 4</td>
      </tr>
      <tr>
        <td class="stub"><b>Torus 6×6 + Cyl 3×10</b></td>
        <td class="c"><b>197/377</b> (≈0,522546)</td>
        <td class="c"><b>932/1777</b> (≈0,524479)</td>
        <td class="c"><b>[1,436488798,&nbsp;1,438414263]</b></td>
        <td class="c"><b>1,933&middot;10<sup>−3</sup> (2,27×)</b></td>
        <td class="c"><b>C11 <code>u128</code> + Lean T2</b></td>
      </tr>
      <tr>
        <td class="stub"><b>Torus 6×6 + Cyl 3×12</b></td>
        <td class="c"><b>0,52263265</b> (&gt;1963/3756)</td>
        <td class="c"><b>0,52447923</b></td>
        <td class="c"><b>[1,436574338,&nbsp;1,438414263]</b></td>
        <td class="c"><b>1,847&middot;10<sup>−3</sup> (2,37×)</b></td>
        <td class="c"><b>Zero-float C11 <code>u128</code></b></td>
      </tr>
      <tr>
        <td class="stub">Liang (2025) [7] (TN)</td>
        <td class="c" colspan="2">0,522577 &lt; <i>C</i><sub>3</sub>(1) &lt; 0,522666 (нестрогая)</td>
        <td class="c">[1,436519,&nbsp;1,436608]</td>
        <td class="c">—</td>
        <td class="c">Нестрогая экстраполяция</td>
      </tr>
    </tbody>
  </table>
</div>

<div class="two-col">
  <h2>IV. Результаты и верификация</h2>

  <h3>A. 2D жёсткие квадраты и спектральное открытие</h3>

  <p>Итоговые 2D-оценки приведены в Таблице I и на Рис. 1. Разбор ошибки <b>E4</b> (отказ LLM от открытых нижних границ) показал, что в периодическом следе антисимметричные шахматные моды входят с весом 1, тогда как в открытой форме <b>1</b><sup>⊤</sup>(<i>T</i><sub><i>n</i></sub><sup>open</sup>)<sup>2<i>r</i></sup><b>1</b> вектор <b>1</b> строго ортогонален всем антисимметричным модам (при чётных <i>n</i> это ведущая мода <i>v</i><sub>2</sub>: ⟨<i>v</i><sub>2</sub>,<b>1</b>⟩²/‖<b>1</b>‖² ≈ 5,65&middot;10<sup>−33</sup> для <i>n</i>=10; при нечётных <i>n</i>=11, 13 ортогональна <i>v</i><sub>3</sub>, а проекция <i>v</i><sub>2</sub> на <b>1</b> подавлена до ~3–4&middot;10<sup>−3</sup>). Поэтому открытая пара (11,13) с 449 орбитами оказалась в 56&thinsp;000× точнее периодической пары (18,20) с 664 орбитами (см. <code>data/fig2_compression_spectrum.png</code>).</p>

  <h3>B. Улучшение строгих 3D-границ</h3>

  <p>Итоговые 3D-оценки приведены в Таблице II и на Рис. 2. Сначала была точно воспроизведена верхняя граница Nagy–Zeger на торе <i>C</i><sub>4</sub>□<i>C</i><sub>6</sub> (18&thinsp;995 состояний): <i>C</i><sub>3</sub>(1) ≤ 0,526880847954 (совпадение до 10 знаков). Затем переход к тору <i>C</i><sub>6</sub>□<i>C</i><sub>6</sub> (2&thinsp;406&thinsp;862 состояний) и гибридному слою строго сузил интервал Nagy–Zeger с обеих сторон: в пакете Lean 4 Tier 2 + C11 до 197/377 ≤ <i>C</i><sub>3</sub>(1) ≤ 932/1777 (рациональная ширина 1,9330&middot;10<sup>−3</sup>; логарифмическая по <i>κ</i><sub>3</sub> — 1,9325&middot;10<sup>−3</sup>, в 2,27× уже), а в максимальном zero-float C11 <code>u128</code> — до 0,52263265 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,52447923 (ширина 1,8466&middot;10<sup>−3</sup>, в 2,37× уже).</p>
</div>

<!-- ==================== PAGE 4: FIG 2 + TABLE III + VERIFICATION + CONCLUSION + REFS ==================== -->
<div class="page-break"></div>

<div class="float-top">
  <figure>
    <img src="__FIG3__" alt="3D bounds">
    <figcaption>Рис. 2. Строгие 3D-границы по <i>C</i><sub>3</sub>(1): (a) схождение тороидальных верхних и гибридных слоевых нижних границ относительно полосы Nagy–Zeger (2000) — обе границы улучшены (в 2,27× в пакете Lean 4 Tier 2 и в 2,37× в C11 <code>u128</code>); (b) симметрийное сжатие 3D-сертификатов (до 248,1× на <code>Torus 6×6</code>).</figcaption>
  </figure>
</div>

<div class="float-mid">
  <div class="table-cap">
    <span class="cap-num">Таблица III</span>
    <span class="cap-title">Ключевые из 16 задокументированных дефектов LLM (полный реестр E1–E16 в errors.md)</span>
  </div>
  <table class="ieee">
    <thead>
      <tr>
        <th style="width:9%">ID</th>
        <th class="stub" style="width:7%">Раунд</th>
        <th style="width:23%">Дефект LLM</th>
        <th style="width:41%">Минимальный контрпример / опровержение</th>
        <th style="width:20%">Исправление</th>
      </tr>
    </thead>
    <tbody>
      <tr><td class="c"><b>E4</b></td><td class="stub c">4</td><td class="l">Отвергла открытые 2D-LB</td><td class="l">Откр. (11,13) (449 орбит) в 56&thinsp;000× точнее период. (18,20) (664)</td><td class="l">Гибридный маршрут</td></tr>
      <tr><td class="c"><b>E5</b></td><td class="stub c">6</td><td class="l">Повторный предел lim<sub><i>q</i></sub>lim<sub><i>n</i></sub></td><td class="l">lim<sub><i>q</i></sub>lim<sub><i>n</i></sub> ≠ lim<sub><i>N</i></sub>; пропущены нечётные и некратные <i>N</i></td><td class="l">Диагональ в <code>Nat</code></td></tr>
      <tr><td class="c"><b>E11</b></td><td class="stub c">11</td><td class="l">Галлюцинация 3D-размеров</td><td class="l">|<i>S</i>(<i>C</i><sub>6</sub>□<i>C</i><sub>6</sub>)|=2&thinsp;406&thinsp;862 (заявлено 1,4&middot;10<sup>6</sup>); <code>Cyl 3×8</code> не бьёт 2000 г.</td><td class="l"><code>Cyl 3×10</code> и <code>3×12</code></td></tr>
      <tr><td class="c"><b>E12</b></td><td class="stub c">11</td><td class="l">Смена знака в 3D LB (<code>Nat</code>)</td><td class="l">На (3,3,8) при <i>N</i>=9: 768 &gt; 729; <i>sE</i><sub>2</sub> − <i>E</i><sub>13</sub> = Θ(<i>N</i>²) &gt; 0</td><td class="l"><i>q</i><sub>2</sub>=⌊(<i>N</i>−<i>b</i><sub>0</sub>−2<i>p</i>)/2⌋</td></tr>
      <tr><td class="c"><b>E14</b></td><td class="stub c">11</td><td class="l"><code>L8</code> к <i>T̃</i> без весов орбит</td><td class="l">Контрпример на <i>P</i><sub>2</sub> (<i>G</i>=ℤ<sub>2</sub>, |<i>O</i>|=1,2): ложь 28 ≤ 25</td><td class="l">Лемма Поднятия</td></tr>
      <tr><td class="c">E1–E3, E6–E10, E13, E15–E16</td><td class="stub c">2–11</td><td class="l">Пропуск работ, <i>k</i>=0, знаки, <i>C</i><sub>2</sub>-коллизия, порядок DP</td><td class="l">Tr(<i>I</i><sub>2</sub><sup>0</sup>)=2&gt;1; <i>C</i><sub>2</sub> мультиграф; |Aut(<i>C</i><sub>4</sub>□<i>C</i><sub>2</sub>)|=48; двудольный DP даёт 2<sup>36</sup> состояний</td><td class="l">Починено в Раундах 8, 13 и Lean 4</td></tr>
    </tbody>
  </table>
</div>

<div class="two-col">
  <h3>C. Двухуровневая верификация в Lean 4 и zero-float аудит</h3>
  <p>Кодовая база Lean 4.20.0 (≈9&thinsp;467 строк, только <code>Init</code>, ноль Mathlib, ноль <code>sorry</code>) честно разделена на два уровня доверия: <b>Tier 1 (Pure Kernel, ноль <code>native_decide</code>)</b> — вся 2D-формализация (<code>HardSquare/</code>), общие 3D-теоремы (<code>Grid3D</code>, <code>Bounds3D</code>), корректность DP (<code>BitmaskDP</code>), точные значения OEIS A292702 до <i>G</i>(3,3,3)=70&thinsp;633 и базовая 3D-граница 0,5152 ≤ <i>C</i><sub>3</sub>(1) ≤ 0,5916 (<code>[propext, Classical.choice, Quot.sound]</code>); <b>Tier 2 (<code>native_decide</code>, <code>Main3D.lean</code>)</b> — 8 крупных проверок (включая 2,4&middot;10<sup>6</sup> состояний <code>Torus 6×6</code>) вычисляются скомпилированным C-кодом <code>libhc3d.so</code>, что обходит ядро Lean (<code>Lean.ofReduceBool</code>) и соответствует уровню доверия независимого zero-float верификатора C11 <code>u128</code>. Оба zero-float верификатора проходят AST-аудит и отклоняют все 16 негативных контролей (NC1–NC16).</p>

  <h3>D. Протокол LLM-loop, роль человека и анализ ошибок LLM</h3>
  <p>Работа построена честно: ручного набора доказательств и кода со стороны человека здесь немного — основной объём рассуждений, 9&thinsp;467 строк Lean 4 и кода C11/Python сгенерирован 14-раундовым <b>LLM-loop</b> в формате <i>LLM-arena</i> (доказатель без инструментов + 4 слепых критика; логи в <code>log/raw/</code>). Роль человека ограничена по объёму, но глубока по постановке: выбор задачи, знание практик формальной верификации, проектирование связки «LLM-loop + база Lean 4» и контроль границ доверия, включая независимую валидацию перехода от Lean к исполняемому коду (<code>native_decide</code> / C11 <code>u128</code> + NC1–NC16). Выявлено 16 дефектов LLM (E1–E16; ключевые в Таблице III, полный реестр в <code>errors.md</code>).</p>

  <h2>V. Заключение и ограничения</h2>
  <p>В 2D впервые получена чисто ядерная верификация границ на <i>κ</i><sub>2</sub>, а в 3D строгие границы Nagy–Zeger [13] улучшены с обеих сторон (2,27× в пакете Lean 4 Tier 2 и 2,37× в C11 <code>u128</code>). <b>Ограничения:</b> (1) замкнутые формулы и алгебраичность <i>κ</i><sub>2</sub>, <i>κ</i><sub>3</sub> остаются открытыми; (2) в Lean 4 доказываются асимптотические неравенства ∀ <i>N</i> ≥ <i>N</i><sub>0</sub> без формализации существования предела; (3) крупные 3D-сертификаты проверяются скомпилированным кодом (<code>native_decide</code> и C11 <code>u128</code>), а не ядром Lean. <b>Воспроизводимость:</b> <code>python src/reproduce.py --no-lean</code> (все 2D и 14 3D-сертификатов + NC1–NC16); при установленном Lean 4.20+ — без флага <code>--no-lean</code>. Ответы к защите — в <code>qa_defense.md</code>, классификация 27 утверждений — в <code>claims.csv</code>.</p>

  <h2>Список литературы</h2>
  <ul class="refs">
    <li><span class="rnum">[1]</span>N.&thinsp;J. Calkin and H.&thinsp;S. Wilf, «The number of independent sets in a grid graph», <i>SIAM J. Discrete Math.</i>, vol. 11, no. 1, pp. 54–60, 1998.</li>
    <li><span class="rnum">[2]</span>R.&thinsp;J. Baxter, «Hard hexagons: exact solution», <i>J. Phys. A</i>, vol. 13, no. 3, pp. L61–L70, 1980.</li>
    <li><span class="rnum">[3]</span>G.&thinsp;S. Joyce, «On the hard-hexagon model and the theory of modular functions», <i>Phil. Trans. R. Soc. A</i>, vol. 325, pp. 643–702, 1988.</li>
    <li><span class="rnum">[4]</span>R.&thinsp;J. Baxter, «Planar lattice gases with nearest-neighbor exclusion», <i>Ann. Comb.</i>, vol. 3, pp. 191–203, 1999.</li>
    <li><span class="rnum">[5]</span>S. Friedland and U.&thinsp;N. Peled, «Theory of computation of multidimensional entropy», <i>Adv. Appl. Math.</i>, vol. 34, pp. 486–522, 2005.</li>
    <li><span class="rnum">[6]</span>R. Pavlov, «Approximating the hard square entropy constant», <i>Ann. Probab.</i>, vol. 40, pp. 2362–2399, 2012.</li>
    <li><span class="rnum">[7]</span>K. Liang, «Independent Set Enumeration and Estimation of Related Constants of Grid Graphs», arXiv:2507.04007, 2025.</li>
    <li><span class="rnum">[8]</span>Y. Svoray, «The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori», arXiv:2608.28332, 2026.</li>
    <li><span class="rnum">[9]</span>K. Engel, «On the Fibonacci number of an <i>m</i> × <i>n</i> lattice», <i>Fibonacci Q.</i>, vol. 28, pp. 72–78, 1990.</li>
    <li><span class="rnum">[10]</span>OEIS A006506 (<i>Independent sets in n×n grid</i>), <code>oeis.org/A006506</code>.</li>
    <li><span class="rnum">[11]</span>OEIS A085850 (<i>Hard square entropy constant</i>), <code>oeis.org/A085850</code>.</li>
    <li><span class="rnum">[12]</span>L. de Moura and S. Ullrich, «The Lean 4 Theorem Prover», <i>CADE-28</i>, LNCS 12699, pp. 625–635, 2021.</li>
    <li><span class="rnum">[13]</span>Z. Nagy and K. Zeger, «Capacity bounds for the 3D (0,1) RLL channel», <i>IEEE Trans. Inf. Theory</i>, vol. 46, pp. 1030–1033, 2000.</li>
    <li><span class="rnum">[14]</span>G. Sabato and M. Molkaraie, «Generalized belief propagation for RLL constraints», <i>IEEE Trans. Commun.</i>, vol. 60, pp. 669–675, 2012.</li>
    <li><span class="rnum">[15]</span>OEIS A292702 (<i>Independent sets in n×n×n grid</i>), <code>oeis.org/A292702</code>.</li>
  </ul>
</div>

</body>
</html>
"""
    return (
        html.replace("__FIG1__", fig1)
        .replace("__FIG3__", fig3)
        .replace("□", '<span class="boxop">&#9633;</span>')
    )


def main() -> None:
    html_path = ROOT / "preprint.html"
    pdf_path = ROOT / "preprint.pdf"
    html_path.write_text(build_html(), encoding="utf-8")
    cmd = [
        "google-chrome",
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu",
        "--no-pdf-header-footer",
        f"--print-to-pdf={pdf_path}",
        html_path.as_uri(),
    ]
    subprocess.run(cmd, check=True)
    print(f"Rendered {pdf_path} ({pdf_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
