# Round 13 — Vibemathing Prover LLM (3D Complete Repair after Blind Review #3)

**Agent:** `math-prover-llm` (`8e4156c5-4d55-43f5-970a-d062b93b0597`, pure-text mathematical prover)
**Task:** Repair all 6 blockers identified by Blind Critic (Round 12) with complete pure-`Nat` proofs and explicit Two-Tier Trust Boundary.

---

Ниже приведён полный исправленный математический план и pure-`Nat` доказательства для 3D-задачи (Раунд 13), устраняющие все 6 блокеров рецензирования.

---

### 1. Область определения, конвенция $C_2 := K_2$ и вырожденные симметрии

1. **Область определения и обозначения:**
   - Все открытые решёточные подсчёты $G(a, b, c) := |\mathcal{I}(P_a \square P_b \square P_c)|$ определены строго при $a, b, c \in \mathbb{N}_+$ ($a, b, c \ge 1$). Для двумерного среза сохраняем равенство $F(a, b) := G(a, b, 1)$ при $a, b \ge 1$.
   - Периодический граф $C_m$ определяется строго при $m \ge 2$:
     - при $m \ge 3$: простой цикл на вершинах $\{0, \dots, m-1\}$ с множеством рёбер $\{\{i, (i+1)\bmod m\} : 0 \le i < m\}$ ($m$ различных рёбер);
     - при $m = 2$: фиксируем $C_2 := K_2$ (простой граф на $\{0, 1\}$ с единственным ребром $\{0, 1\}$, без петель и кратных рёбер).
   - Соответственно, цилиндрические и тороидальные величины $G^{\mathrm{po}}(m, b, c) := |\mathcal{I}(C_m \square P_b \square P_c)|$ определены при $m \ge 2$, $b, c \ge 1$, а $G^{\mathrm{ppo}}(m, n, c) := |\mathcal{I}(C_m \square C_n \square P_c)|$ — при $m, n \ge 2$, $c \ge 1$.

2. **Явное доказательство $\mathrm{Tr}(A_1^2) = G^{\mathrm{po}}(2, b, c)$ для $C_2 := K_2$:**
   Пусть $A_1 := T_{b,c}^{\mathrm{oo}}$ — матрица совместимости двух открытых $b \times c$ слоёв: $(A_1)_{x,y} = 1$, если $\forall u \in V(P_b \square P_c),\; x_u y_u = 0$, и $(A_1)_{x,y} = 0$ иначе. Поскольку $(A_1)_{x,y} \in \{0, 1\}$ (значит $(A_1)_{x,y}^2 = (A_1)_{x,y}$) и $A_1$ симметрична ($(A_1)_{y,x} = (A_1)_{x,y}$):
   $$\mathrm{Tr}(A_1^2) = \sum_{x \in \mathcal{I}(P_b \square P_c)} \sum_{y \in \mathcal{I}(P_b \square P_c)} (A_1)_{x,y}(A_1)_{y,x} = \sum_{x, y} (A_1)_{x,y}^2 = \sum_{x, y} (A_1)_{x,y}.$$
   Последняя сумма подсчитывает в точности пары $(x, y)$ независимых множеств на слоях $0$ и $1$, совместимых по единственному ребру $\{0, 1\}$ графа $C_2 := K_2$, то есть $|\mathcal{I}(K_2 \square P_b \square P_c)| = G^{\mathrm{po}}(2, b, c)$.
   При $2p \ge 4$ все $2p$ рёбер простого цикла $C_{2p}$ различны, поэтому развёртывание следа $\mathrm{Tr}(A_1^{2p}) = \sum_{x^{(0)},\dots,x^{(2p-1)}} \prod_{i=0}^{2p-1} (A_1)_{x^{(i)}, x^{(i+1 \bmod 2p)}}$ даёт $G^{\mathrm{po}}(2p, b, c)$. Таким образом, $\mathrm{Tr}(A_1^{2p}) = G^{\mathrm{po}}(2p, b, c)$ справедливо при **всех** $p \ge 1$.

3. **Вырожденные случаи групп автоморфизмов 2D-графов:**
   - **$C_2$:** $\mathrm{Aut}(C_2) = \mathrm{Aut}(K_2) = S_2$ имеет порядок $2$ (формула $2m$ для $D_m$ при $m \ge 3$ дала бы $4$, что неверно, так как сдвиг на $1$ и отражение на $K_2$ совпадают).
   - **$C_2 \square C_2 \cong C_4$:** полная группа $\mathrm{Aut}(C_2 \square C_2) = D_4$ имеет порядок $8$ (совпадает с $|S_2 \wr S_2| = 8$).
   - **$C_4 \square C_2 \cong Q_3$ (куб):** из-за разложения $C_4 \cong K_2 \square K_2$ граф является $3$-кубом, поэтому $|\mathrm{Aut}(C_4 \square C_2)| = 2^3 \cdot 3! = 48$ (а не $|D_4|\cdot|S_2| = 16$).
   - **$C_4 \square C_4 \cong Q_4$ ($4$-гиперкуб):** $|\mathrm{Aut}(C_4 \square C_4)| = 2^4 \cdot 4! = 384$ (а не $|D_4 \wr S_2| = 128$).
   - **$P_2 \square C_2 \cong C_4$:** $|\mathrm{Aut}(P_2 \square C_2)| = 8$ (присутствует перестановка осей).
   - **$P_3 \square C_2 \cong P_3 \square P_2$:** так как $P_3$ и $C_2$ неизоморфны и $\mathrm{Aut}(C_2) = S_2$, имеем $\mathrm{Aut}(P_3 \square C_2) \cong \mathbb{Z}_2 \times S_2$ порядка $4$ (а не $2 \cdot (2\cdot 2) = 8$).
   *(При этом любая подгруппа $G \le \mathrm{Aut}(\Gamma)$ — например, каноническая $D_4 \wr S_2$ внутри $\mathrm{Aut}(Q_4)$ — допустима в лемме поднятия, тогда как использование полной группы $\mathrm{Aut}(Q_4)$ даёт ещё большее сжатие.)*

---

### 2. Строгая 3D верхняя оценка (Теорема 3D-UB в чистом `Nat`)

#### Общая матричная лемма `L6_gen` в `Nat`
Пусть $d \in \mathbb{N}_+$, матрица $A \in \mathbb{N}^{d \times d}$ симметрична ($A^\top = A$), и $p, k \in \mathbb{N}_+$. Положим $B := A^p$. Тогда:
$$\mathbf{1}^\top A^{2pk} \mathbf{1} \le d \cdot \big(\mathrm{Tr}(A^{2p})\big)^k.$$
*Доказательство:*
1. Поскольку $A^\top = A$, индукцией по $p$ имеем $B^\top = B$, а значит $(B^k)^\top = B^k$. Отсюда $\mathbf{1}^\top A^{2pk} \mathbf{1} = \mathbf{1}^\top (B^k)^\top (B^k) \mathbf{1} = \sum_{i=1}^d \big((B^k \mathbf{1})_i\big)^2 = \|B^k \mathbf{1}\|_2^2$.
2. Применяя `Nat`-неравенство Коши–Шварца ($2\|x\|_2^2\|y\|_2^2 \ge 2\langle x, y\rangle^2$ из тождества $a^2+b^2 \ge 2ab$) к $i$-й строке матрицы $B^k$ и вектору $\mathbf{1} \in \mathbb{N}^d$:
   $$\left(\sum_{j=1}^d (B^k)_{i,j} \cdot 1\right)^2 \le \left(\sum_{j=1}^d (B^k)_{i,j}^2\right) \cdot d.$$
   Суммируя по $i = 1, \dots, d$, получаем $\|B^k \mathbf{1}\|_2^2 \le d \cdot \|B^k\|_F^2$.
3. По субмультипликативности $\|XY\|_F^2 \le \|X\|_F^2 \|Y\|_F^2$ (из `Nat`-Коши–Шварца к строкам $X$ и столбцам $Y$) индукцией по $k \ge 1$ имеем $\|B^k\|_F^2 \le (\|B\|_F^2)^k$.
4. В силу симметричности $B$: $\|B\|_F^2 = \sum_{i,j=1}^d B_{i,j}^2 = \sum_{i,j=1}^d B_{i,j} B_{j,i} = \mathrm{Tr}(B^2) = \mathrm{Tr}(A^{2p})$. Объединяя (1)–(4), получаем требуемое неравенство. $\blacksquare$

#### Неравенство для $G(2pk, 2q\ell, c)$
Пусть $p, q, k, \ell, c \in \mathbb{N}_+$.
1. Положим $A_1 := T_{2q\ell, c}^{\mathrm{oo}}$ (размер $d_1 = G(1, 2q\ell, c) \ge 1$, симметрична) и $B_1 := A_1^p$. По монотонности и лемме `L6_gen` применённой к $(A_1, p, k)$:
   $$G(2pk, 2q\ell, c) \le G(2pk + 1, 2q\ell, c) = \mathbf{1}^\top A_1^{2pk} \mathbf{1} \le G(1, 2q\ell, c) \cdot \big(\mathrm{Tr}(A_1^{2p})\big)^k = G(1, 2q\ell, c) \cdot \big(G^{\mathrm{po}}(2p, 2q\ell, c)\big)^k.$$
2. Положим $A_2 := T_{2p, c}^{\mathrm{po}}$ — симметричную $\{0,1\}$-матрицу совместимости допустимых конфигураций на цилиндрическом срезе $C_{2p} \square P_c$ (размер $d_2 = G^{\mathrm{po}}(2p, 1, c) \ge 1$) и $B_2 := A_2^q$. Так как $\mathrm{Tr}(A_2^{2q}) = G^{\mathrm{ppo}}(2p, 2q, c)$ при всех $q \ge 1$ (с учётом $C_2 := K_2$), лемма `L6_gen` для $(A_2, q, \ell)$ даёт:
   $$G^{\mathrm{po}}(2p, 2q\ell, c) \le G^{\mathrm{po}}(2p, 2q\ell + 1, c) = \mathbf{1}^\top A_2^{2q\ell} \mathbf{1} \le G^{\mathrm{po}}(2p, 1, c) \cdot \big(G^{\mathrm{ppo}}(2p, 2q, c)\big)^\ell.$$
3. Подставляя шаг 2 в шаг 1 (все величины в $\mathbb{N}_+$), получаем для всех $p, q, k, \ell, c \ge 1$:
   $$G(2pk, 2q\ell, c) \le G(1, 2q\ell, c) \cdot \big(G^{\mathrm{po}}(2p, 1, c)\big)^k \cdot \big(G^{\mathrm{ppo}}(2p, 2q, c)\big)^{k\ell}.$$

#### Теорема 3D-UB (диагональная верхняя граница в чистом `Nat`)
**Формулировка:** Пусть $p, q \in \mathbb{N}_+$, $T := T_{2p, 2q}^{\mathrm{tor}}$ — матрица перехода для $C_{2p}\square C_{2q}$ размера $D := Z_2^{\mathrm{per}}(2p, 2q)$. Пусть даны $v \in \mathbb{N}_+^D$ с $v_{\min} := \min_x v_x \ge 1$, $S_v := \sum_x v_x \ge 1$, и $P, Q, A, B \in \mathbb{N}_+$ ($P, Q, A, B \ge 1$) такие, что $Q (T v)_x \le P v_x$ для всех $x$, и
$$B^{4pq} P < A^{4pq} Q.$$
Тогда существует явно вычислимое $N_0 \in \mathbb{N}_+$ такое, что для всех $N \ge N_0$:
$$B^{N^3} G(N, N, N) \le A^{N^3}.$$

**Доказательство:**
1. *Обоснование $P \ge Q$:* Возьмём $x_0$ с $v_{x_0} = v_{\min} \ge 1$. Конфигурация $x_0$ совместима с пустой конфигурацией $\mathbf{0}$ (а при $x_0 = \mathbf{0}$ — со всеми $D \ge 7$ конфигурациями тора; при $x_0 \neq \mathbf{0}$ — ещё и со сдвигом на $1$ по первой оси, так как $2p \ge 2$ и в $x_0$ нет смежных единиц). Поэтому в $x_0$-й строке $T$ есть не менее двух единиц, откуда $P v_{\min} \ge Q (Tv)_{x_0} \ge 2 Q v_{\min} \ge Q v_{\min}$, и сокращая на $v_{\min} \ge 1$ имеем $P \ge Q$.
2. *Сертификатная оценка на $G^{\mathrm{ppo}}(2p, 2q, N)$:* Для $N = t + 1$ ($t \in \mathbb{N}$) индукция по $t$ даёт $Q^t (T^t v)_x \le P^t v_x$, откуда $v_{\min} Q^t G^{\mathrm{ppo}}(2p, 2q, N) = v_{\min} Q^t (\mathbf{1}^\top T^t \mathbf{1}) \le Q^t (\mathbf{1}^\top T^t v) \le S_v P^t$. Умножая на $Q \ge 1$ и используя $Q P^t \le P^{t+1} = P^N$, получаем:
   $$v_{\min} Q^N G^{\mathrm{ppo}}(2p, 2q, N) \le S_v P^N.$$
3. *Округление произвольного $N \ge 1$:* Выбираем $k, \ell \in \mathbb{N}_+$ и $r_1 \in \{0,\dots,2p-1\}$, $r_2 \in \{0,\dots,2q-1\}$ так, что $2pk = N + r_1$ и $2q\ell = N + r_2$. Тогда $1 \le k \le N$, $1 \le \ell \le N$ (следовательно $k\ell \le N^2$), $2pk \le 2pN$, $2q\ell \le 2qN$, и
   $$4pq k\ell N = (N + r_1)(N + r_2) N = N^3 + d N,$$
   где $d := (r_1 + r_2) N + r_1 r_2 \le (2p + 2q - 2) N + (2p-1)(2q-1) N = (4pq - 1) N$, так что $d N \le (4pq - 1) N^2$.
4. *Сборка оценки на $G(N,N,N)$:* Из $G(N,N,N) \le G(2pk, 2q\ell, N)$, неравенств $G(1, 2q\ell, N) \le 2^{2q\ell N} \le 2^{2q N^2}$ и $G^{\mathrm{po}}(2p, 1, N) \le G(2p, 1, N) \le 2^{2p N}$ (в степени $k \le N$ даёт $2^{2p N^2}$), и оценки шага 2, возведённой в степень $k\ell$:
   $$v_{\min}^{k\ell} Q^{k\ell N} G(N, N, N) \le 2^{(2p + 2q) N^2} S_v^{N^2} P^{k\ell N}.$$
5. *Неравенство без делений:* Умножим обе части на $B^{4pq k\ell N} A^{dN} \ge 1$ (используя $4pq k\ell N = N^3 + dN$):
   $$\underbrace{v_{\min}^{k\ell} A^{dN} B^{dN} Q^{k\ell N}}_{=: M} \big(B^{N^3} G(N, N, N)\big) \le 2^{(2p+2q)N^2} S_v^{N^2} A^{dN} \big(B^{4pq} P\big)^{k\ell N}.$$
   Положим $U := A^{4pq} Q$, $L := B^{4pq} P$ ($U > L \ge 1$) и $K := 2^{2p+2q} S_v A^{4pq - 1} \in \mathbb{N}_+$. Так как $dN \le (4pq - 1)N^2$, правый префактор не превосходит $K^{N^2}$.
   С другой стороны, поскольку $v_{\min}, B \ge 1$:
   $$M \cdot A^{N^3} = v_{\min}^{k\ell} B^{dN} Q^{k\ell N} A^{N^3 + dN} = v_{\min}^{k\ell} B^{dN} U^{k\ell N} \ge U^{k\ell N}.$$
6. *Выбор $N_0$ и сокращение:* Положим $N_0 := 4pq \cdot K \cdot L \in \mathbb{N}_+$. Для всех $N \ge N_0$ имеем
   $$4pq \cdot (k\ell N) = (2pk)(2q\ell) N \ge N^3 \ge (4pq \cdot K \cdot L) N^2 = 4pq \cdot (K L N^2).$$
   Сокращая на $4pq \ge 4 > 0$ в `Nat`, получаем $k\ell N \ge (KL) N^2$, т. е. $k\ell N = (KL) N^2 + r'$ ($r' \in \mathbb{N}$). По неравенству Бернулли в `Nat` ($U^{KL} \ge K L^{KL}$), возведённому в степень $N^2$, и из $U^{r'} \ge L^{r'}$:
   $$U^{k\ell N} = (U^{KL})^{N^2} U^{r'} \ge K^{N^2} L^{(KL)N^2} L^{r'} = K^{N^2} L^{k\ell N}.$$
   Следовательно, $M \cdot B^{N^3} G(N, N, N) \le M \cdot A^{N^3}$. Так как $v_{\min}, A, B, Q \ge 1$, то $M \ge 1 > 0$; сокращение на $M$ в `Nat` даёт $B^{N^3} G(N, N, N) \le A^{N^3}$. $\blacksquare$

---

### 3. Строгая 3D нижняя оценка (Теорема 3D-LB в чистом `Nat`, путь (а) без перемены знака)

#### Лог-выпуклость открытых слоёв по нечётной ширине
Для любых фиксированных $b, c \in \mathbb{N}_+$ пусть $T := T_{b, c}^{\mathrm{oo}}$ (симметрична, размер $\ge 1$). Положим $f_j := G(2j+1, b, c) = \mathbf{1}^\top T^{2j} \mathbf{1} = \|T^j \mathbf{1}\|_2^2 \ge 1$ для всех $j \in \mathbb{N}$.
1. Для любого $j \ge 1$ по `Nat`-Коши–Шварцу к $T^{j-1}\mathbf{1}$ и $T^{j+1}\mathbf{1}$:
   $$f_j^2 = \langle T^{j-1}\mathbf{1},\, T^{j+1}\mathbf{1} \rangle^2 \le \|T^{j-1}\mathbf{1}\|_2^2 \, \|T^{j+1}\mathbf{1}\|_2^2 = f_{j-1} f_{j+1}.$$
2. *(Необходимость нечётности: при чётном $m = 2$, $b=c=1$ неравенство ломается: $G(2,1,1)G(6,1,1) = 3 \cdot 21 = 63 < 64 = 8^2 = G(4,1,1)^2$.)*
3. Для любых $r_0, q \in \mathbb{N}$: сначала индукцией по $j \ge 1$ получаем $f_{r_0+1} f_{r_0+j} \le f_{r_0} f_{r_0+j+1}$ (сокращение при переходе $j \to j+1$ идёт на $f_{r_0+j} \ge 1$); затем индукцией по $q \in \mathbb{N}$ (без `q - 1` в показателе!) получаем $f_{r_0}^q f_{r_0+q} \ge f_{r_0} f_{r_0+1}^q \ge f_{r_0+1}^q$ (так как $f_{r_0} \ge 1$).
   В терминах нечётного $m = 2r_0 + 1 \ge 1$:
   $$\forall q \in \mathbb{N}:\quad G(m, b, c)^q \, G(m+2q, b, c) \ge G(m+2, b, c)^q.$$

#### Теорема 3D-LB (диагональная нижняя граница в чистом `Nat`)
**Формулировка:** Пусть $m = 2r_1 + 1 \ge 1$, $n = 2r_2 + 1 \ge 1$ ($r_1, r_2 \in \mathbb{N}$) — нечётные ширины, $s \in \mathbb{N}_+$ ($2s \ge 2$ — чётная ширина цилиндра $P_m \square C_{2s}$). Пусть даны три целочисленных сертификата со строго положительными векторами и скалярами ($v_{\min}, S_v, u_{\min}, S_u, w_{\max}, S_w \ge 1$, $P_i, Q_i \ge 1$):
1. на $T_1 := T_{m+2, n}^{\mathrm{oo}}$: $Q_1 T_1 v \le P_1 v$ ($v > 0$, верхняя оценка);
2. на $T_2 := T_{m, 2s}^{\mathrm{opo}}$: $Q_2 T_2 u \le P_2 u$ ($u > 0$, верхняя оценка);
3. на $T_3 := T_{m+2, n+2}^{\mathrm{oo}}$: $Q_3 T_3 w \ge P_3 w$ ($w > 0$, нижняя оценка);

и пусть $A, B \in \mathbb{N}_+$ ($A, B \ge 1$) удовлетворяют строгому условию:
$$A^{4s} P_2 P_1^s Q_3^s < B^{4s} Q_2 P_3^s Q_1^s.$$
Тогда существует явно вычислимое $N_0 \in \mathbb{N}_+$ такое, что для всех $N \ge N_0$:
$$A^{N^3} \le B^{N^3} G(N, N, N).$$

**Доказательство (путь (а) — строгое доминирование $4E < N^3$ при всех $N$):**
1. *Выбор разложений (для $N \ge m + n + 2s + 2$):*
   - По 1-й оси делим $N - m$ на $2$: $N = m + 2q + u_1$ ($u_1 \in \{0, 1\}$, $q \ge 1$), откуда $2q \le N$ и $2q + m + 1 \ge N$.
   - По 2-й оси усекаем длину до $b := n + 2r \le N - 2s$: делим $N - 2s - n$ на $2$: $N - 2s = n + 2r + u_2$ ($u_2 \in \{0, 1\}$, $r \ge 1$), откуда $2r < b \le N - 2s < N$ и $2r + n + 2s + 1 \ge N$.
   - Выбираем $k_2 = \lceil b / (2s) \rceil \in \mathbb{N}_+$ так, что $b \le 2s k_2 \le b + 2s - 1 \le N - 1 < N$.
   - В частности, $2r + n \le 2s k_2 \le 2r + n + 2s - 1$. Поскольку $2s k_2$ и $2r$ чётны, их разность $\delta_1 = 2s k_2 - 2r \ge n + 1 \ge 2$ чётна; положим $\Delta := \delta_1 / 2 = s k_2 - r \in \mathbb{N}_+$. Имеем точную двустороннюю оценку:
     $$1 \le \Delta \le r_2 + s.$$
   - Запишем $N = t + 1$ ($t \in \mathbb{N}_+$) и положим $E := q r t \in \mathbb{N}_+$. Тогда $4E = (2q)(2r) t < N^3$ **всегда**, так что существует $d_3 \in \mathbb{N}_+$ с $4E + d_3 = N^3$. Оценим $d_3$ сверху без вычитаний:
     $$d_3 = N^3 - (2q)(2r)t = (N - 2q) N^2 + 2q (N - 2r) N + 2q \cdot 2r (N - t) \le M_3 N^2,$$
     где $M_3 := m + n + 2s + 3$ (так как $N - 2q \le m+1$, $N - 2r \le n + 2s + 1$, $N - t = 1$, $2q \le N$, $2r \le N$).

2. *Применение открытой лог-выпуклости и монотонности:*
   Поскольку $b \le N$ и $m + 2q \le N$, по монотонности $G(N, N, N) \ge G(N, b, N) \ge G(m + 2q, b, N)$. Применяя лог-выпуклость по 1-й оси (при фиксированной 2-й оси $b$):
   $$G(m, b, N)^q \, G(N, N, N) \ge G(m, b, N)^q \, G(m + 2q, b, N) \ge G(m+2, b, N)^q.$$
   Применяя лог-выпуклость по 2-й оси к $G(m+2, b, N) = G(m+2, n+2r, N)$:
   $$G(m+2, n, N)^r \, G(m+2, b, N) \ge G(m+2, n+2, N)^r.$$
   Возводя второе неравенство в степень $q$ и подставляя в первое (после умножения на $G(m+2, n, N)^{qr} \ge 1$):
   $$G(m, b, N)^q \cdot G(m+2, n, N)^{qr} \cdot G(N, N, N) \ge G(m+2, n+2, N)^{qr}.$$

3. *Сжатие знаменателя $G(m, b, N)$ в цилиндр $C_{2s}$:*
   По монотонности $G(m, b, N) \le G(m, 2s k_2, N)$. Применяя лемму `L6_gen` к симметричной матрице $T_{m, N}^{\mathrm{oo}}$ (размера $G(m, 1, N) \le 2^{mN}$) и показателям $(s, k_2)$:
   $$G(m, b, N) \le G(m, 2s k_2, N) \le 2^{mN} \cdot \big(G^{\mathrm{opo}}(m, 2s, N)\big)^{k_2}.$$
   Возведём неравенство шага 2 в степень $4s$, подставим эту оценку и используем $4s q k_2 = 4 q (r + \Delta) = 4qr + 4q\Delta$:
   $$2^{4sqmN} \cdot \big(G^{\mathrm{opo}}(m, 2s, N)\big)^{4qr + 4q\Delta} \cdot \big(G^{\mathrm{oo}}(m+2, n, N)\big)^{4sqr} \cdot G(N, N, N)^{4s} \ge \big(G^{\mathrm{oo}}(m+2, n+2, N)\big)^{4sqr}.$$

4. *Подстановка трёх сертификатов (в `Nat`, без делений):*
   Из трёх сертификатов индукцией по $t = N - 1$ имеем:
   $$v_{\min} Q_1^t G^{\mathrm{oo}}(m+2, n, N) \le S_v P_1^t, \qquad u_{\min} Q_2^t G^{\mathrm{opo}}(m, 2s, N) \le S_u P_2^t, \qquad w_{\max} Q_3^t G^{\mathrm{oo}}(m+2, n+2, N) \ge S_w P_3^t.$$
   Положим:
   $$M := 2^{4sqmN} \cdot S_u^{4(qr+q\Delta)} \cdot P_2^{4E + 4q\Delta t} \cdot S_v^{4sqr} \cdot P_1^{4sE} \cdot w_{\max}^{4sqr} \cdot Q_3^{4sE} \ge 1.$$
   Из шага 3 и трёх сертификатов следует:
   $$M \cdot \big(B^{4s N^3} G(N, N, N)^{4s}\big) \ge u_{\min}^{4(qr+q\Delta)} \cdot Q_2^{4E + 4q\Delta t} \cdot v_{\min}^{4sqr} \cdot Q_1^{4sE} \cdot S_w^{4sqr} \cdot P_3^{4sE} \cdot B^{4s N^3}.$$
   Подставляя $4s N^3 = 16s E + 4s d_3$:
   - в правой части стоит $L_{\mathrm{coeff}} \cdot U_{\mathrm{lb}}^{4E}$, где $U_{\mathrm{lb}} := B^{4s} Q_2 P_3^s Q_1^s$ и $L_{\mathrm{coeff}} := u_{\min}^{4(qr+q\Delta)} Q_2^{4q\Delta t} v_{\min}^{4sqr} S_w^{4sqr} B^{4s d_3} \ge 1$;
   - произведение $M \cdot A^{4s N^3}$ равно $U_{\mathrm{coeff}} \cdot L_{\mathrm{lb}}^{4E}$, где $L_{\mathrm{lb}} := A^{4s} P_2 P_1^s Q_3^s$ и
     $$U_{\mathrm{coeff}} := 2^{4sqmN} \cdot S_u^{4(qr+q\Delta)} \cdot P_2^{4q\Delta t} \cdot S_v^{4sqr} \cdot w_{\max}^{4sqr} \cdot A^{4s d_3}.$$

5. *Выбор явной константы $K$ и порога $N_0$:*
   Используем $2q \le N$, $2r \le N$, $t \le N$, $\Delta \le r_2 + s$ и $d_3 \le M_3 N^2$:
   - $4sqmN \le 2sm N^2$;
   - $4(qr + q\Delta) \le (1 + 2r_2 + 2s) N^2$;
   - $4q\Delta t \le 2(r_2 + s) N^2$;
   - $4sqr \le s N^2$;
   - $4s d_3 \le 4s M_3 N^2$.
   Следовательно, $U_{\mathrm{coeff}} \le K^{N^2}$ для явной константы:
   $$K := 2^{2sm} \cdot S_u^{1 + 2r_2 + 2s} \cdot P_2^{2(r_2 + s)} \cdot S_v^s \cdot w_{\max}^s \cdot A^{4s M_3} \in \mathbb{N}_+.$$
   По условию $U_{\mathrm{lb}} > L_{\mathrm{lb}} \ge 1$. Выберем:
   $$N_0 := \max\big(m + n + 2s + 2,\;\; M_3 + K \cdot L_{\mathrm{lb}}\big).$$
   Тогда при всех $N \ge N_0$ из $4E + M_3 N^2 \ge N^3 \ge (M_3 + K L_{\mathrm{lb}}) N^2$ после сокращения на $M_3 N^2$ имеем $4E \ge (K L_{\mathrm{lb}}) N^2$. По неравенству Бернулли $U_{\mathrm{lb}}^{K L_{\mathrm{lb}}} \ge K L_{\mathrm{lb}}^{K L_{\mathrm{lb}}}$, откуда $L_{\mathrm{coeff}} U_{\mathrm{lb}}^{4E} \ge U_{\mathrm{lb}}^{4E} \ge K^{N^2} L_{\mathrm{lb}}^{4E} \ge U_{\mathrm{coeff}} L_{\mathrm{lb}}^{4E} = M \cdot A^{4s N^3}$.
   Итого $M \cdot B^{4s N^3} G(N, N, N)^{4s} \ge M \cdot A^{4s N^3}$. Сокращая на $M \ge 1$ и извлекая монотонность $X^{4s} \le Y^{4s} \implies X \le Y$ в $\mathbb{N}$, получаем $A^{N^3} \le B^{N^3} G(N, N, N)$. $\blacksquare$

---

### 4. Односайтовый DP-оператор $T = M_{mn}\cdots M_1$ и алгоритм без хэшей

1. **Формальное определение $M_k$ как линейного оператора:**
   Вершины $G_{\text{2D}} = (V, E)$ упорядочены построчно (row-major): $u_{i\cdot n + j} = (i, j)$ ($0 \le i < m$, $0 \le j < n$). Для $0 \le k \le mn$ пусть $A_k = \{u_0, \dots, u_{k-1}\}$, $B_k = \{u_k, \dots, u_{mn-1}\}$, $G_k = (V, E(A_k) \cup E(B_k))$, $S_k = \mathcal{I}(G_k)$ ($S_0 = S_{mn} = S$).
   Для $k \in \{1, \dots, mn\}$ ($u = u_{k-1}$) линейный оператор $M_k : \mathbb{N}^{S_{k-1}} \to \mathbb{N}^{S_k}$ действует на вектор $x \in \mathbb{N}^{S_{k-1}}$ по правилу:
   $$(M_k x)_{h'} := \sum_{h \in S_{k-1}} (M_k)_{h', h}\, x_h \qquad (h' \in S_k),$$
   где $(M_k)_{h', h} = 1$ тогда и только тогда, когда:
   - $\forall v \neq u,\; h'_v = h_v$;
   - $h_u \cdot h'_u = 0$;
   - $h'_u = 1 \implies \forall v \in N_{G_{\text{2D}}}(u) \cap A_{k-1},\; h_v = 0$.

2. **Доказательство наследственности и единственности траектории ($T = M_{mn}\cdots M_1$):**
   - *Наследственность ($h \in S_{k-1} \land (M_k)_{h',h} = 1 \implies h' \in S_k$):* На $A_k = A_{k-1}\cup\{u\}$ внутри $A_{k-1}$ рёбер с двумя $1$ нет (т. к. $h \in S_{k-1}$), а рёбра между $u$ и $A_{k-1}$ проверены третьим условием $M_k$; на $B_k = B_{k-1}\setminus\{u\}$ имеем сужение независимого множества $h|_{B_{k-1}}$, что сохраняет независимость; рёбер между $A_k$ и $B_k$ в $G_k$ нет.
   - *Единственность и равенство матриц:* Для любых $\sigma, \tau \in S$ рассмотрим произведение $(M_{mn}\cdots M_1)_{\tau, \sigma}$. На шаге $k$ может измениться только координата $u_{k-1}$, следовательно по индукции по $k$ единственная допустимая промежуточная последовательность имеет вид $h^{(k)}_v = \tau_v$ ($v \in A_k$) и $h^{(k)}_v = \sigma_v$ ($v \in B_k$). Поскольку $\tau, \sigma \in S$, сужения $\tau|_{A_k}$ и $\sigma|_{B_k}$ автоматически независимы (т.е. $h^{(k)} \in S_k$), а при $\tau_{u_{k-1}} = 1$ условие $\tau_v = 0$ для $v \in N(u_{k-1}) \cap A_{k-1}$ выполнено автоматически. Единственным условием остаётся $h^{(k-1)}_{u_{k-1}} h^{(k)}_{u_{k-1}} = \sigma_{u_{k-1}} \tau_{u_{k-1}} = 0$ для всех $k=1,\dots,mn$, откуда $(M_{mn}\cdots M_1)_{\tau,\sigma} = \prod_{u \in V}(1 - \sigma_u\tau_u) = T_{\tau,\sigma}$.

3. **Бесхэшный алгоритм `splitDP + addW1 + mergeKV` без $\log |S_k|$:**
   Вектор $x^{(k-1)} \in \mathbb{N}^{S_{k-1}}$ представляется строго возрастающим по битовой маске ключей массивом пар `(h, val)`. На шаге $k$ ($u = u_{k-1}$, `bit = 1 <<< u`, `newNbrMask` $= \sum_{v \in N(u)\cap A_{k-1}} 2^v$):
   - **`splitDP`:** За один линейный проход $O(|S_{k-1}|)$ разделяет массив на две подпоследовательности:
     - `Z0`: пары $(h, \mathrm{val})$ с $h_u = 0$ (ключи без изменений, строго возрастают);
     - `Z1_clr`: пары $(h \oplus \mathrm{bit}, \mathrm{val})$ для $h$ с $h_u = 1$ (одновременное вычитание $2^u$ из возрастающих ключей с $h_u=1$ строго сохраняет возрастание).
   - **`addW1`:** За один проход $O(|\text{Z0}|)$ по `Z0` отбирает пары с `(h &&& newNbrMask) == 0` и формирует список `W1` из пар $(h \lor \mathrm{bit}, \mathrm{val})$ (прибавление $2^u$ к возрастающим ключам с $h_u=0$ строго сохраняет возрастание).
   - **`mergeKV`:** Применяет двухпутевое слияние (`two-pointer merge`) с суммированием значений на совпавших ключах: сначала сливает отсортированные `Z0` и `Z1_clr` в `Z_all`, затем `Z_all` и `W1` в $x^{(k)} \in \mathbb{N}^{S_k}$ за время $O(|S_{k-1}| + |S_k|)$ без хэширования и без двоичного поиска.
   - **Ресурсы и архитектурная несовместимость:**
     - Полная трудоёмкость шага $T x$: время $O\!\left(\sum_{k=0}^{mn}|S_k|\right)$, память $O(\max_k |S_k|)$. Для тора $C_6 \square C_6$ ($|S| = 2\,406\,862$) пиковый промежуточный слой велик: $\max_k |S_k| \ge 5{,}33 \cdot 10^6$ состояний.
     - Операторы $M_k$ **архитектурно несовместимы** с орбитной редукцией самой матрицы перехода: гибридные множества $S_k$ не инвариантны относительно группы автоморфизмов $G \le \mathrm{Aut}(G_{\text{2D}})$ (разбиение $V = A_k \sqcup B_k$ не сохраняется сдвигами и отражениями). Поэтому **орбитная редукция используется исключительно для компактного хранения сертификата** $\tilde{v} \in \mathbb{N}_+^{S/G}$, вектор $v$ разворачивается на $S$ формулой $v_x := \tilde{v}_{[x]}$, а вычисление $T v$ для проверки $Q(Tv) \le Pv$ выполняется односайтовым DP на полном пространстве $S$.

---

### 5. Исправление `L8` и Лемма Поднятия (Orbit Lifting Lemma)

#### Признание ошибки Раунда 11
Утверждение вида `L8` при прямом применении к фактор-матрице $\widetilde{T}$ (как если бы она действовала на пространстве размера $r$ с суммированием $\mathbf{1}_r^\top \widetilde{T}^t \mathbf{1}_r$ или с потерей кратностей орбит $|\mathcal{O}_i|$) **неверно**. Контрпример на $P_2$ ($m=2$): орбиты $O_1 = \{(0,0)\}$ ($|O_1|=1$), $O_2 = \{(0,1),(1,0)\}$ ($|O_2|=2$), фактор-матрица $\widetilde{T} = \begin{pmatrix}1 & 2 \\ 1 & 1\end{pmatrix}$. Для $\tilde{v} = (3, 2)$ и $(P,Q) = (5, 2)$ имеем $2\widetilde{T}\tilde{v} = (14,10) \le (15,10) = 5\tilde{v}$. При подстановке $t=1$, $F(2,2)=7$, $\tilde{v}_{\min}=2$, но забывании весов $|O_i|$ (использовании $\sum \tilde{v}_i = 5$ вместо $S_v = 1\cdot 3 + 2\cdot 2 = 7$) возникает ложное неравенство $2 \cdot 2 \cdot 7 = 28 \le 5 \cdot 5 = 25$.

#### Строгая Лемма Поднятия (Orbit Lifting Lemma)
Пусть $G_{\text{2D}} = (V, E)$, $S = \mathcal{I}(G_{\text{2D}})$, $T \in \{0,1\}^{S \times S}$ — полная матрица переноса ($T_{x,y}=1 \iff \forall u\in V,\; x_u y_u = 0$), и $G \le \mathrm{Aut}(G_{\text{2D}})$. Разобьём $S$ на непустые $G$-орбиты $\mathcal{O}_1, \dots, \mathcal{O}_r$; обозначим $[x] \in \{1,\dots,r\}$ индекс орбиты состояния $x \in S$, и зафиксируем представителей $x_i \in \mathcal{O}_i$. Положим:
$$\widetilde{T}_{i, j} := \sum_{y \in \mathcal{O}_j} T_{x_i, y}.$$
Для любого вектора $\tilde{v} \in \mathbb{N}_+^r$ определим его **подъём** $v \in \mathbb{N}_+^S$ формулой $v_x := \tilde{v}_{[x]}$. Тогда:

1. **Корректность и независимость от представителя:** Если $x, x' \in \mathcal{O}_i$, то $\exists g \in G:\; x' = g(x)$. Так как $g$ биективно отображает $\mathcal{O}_j$ на $\mathcal{O}_j$ и сохраняет матрицу переноса ($T_{g(x), g(y)} = T_{x,y}$), то $\sum_{y \in \mathcal{O}_j} T_{x', y} = \sum_{y \in \mathcal{O}_j} T_{g(x), g(y)} = \sum_{y \in \mathcal{O}_j} T_{x, y} = \widetilde{T}_{i, j}$.
2. **Тождество действия $(T v)_x = (\widetilde{T} \tilde{v})_{[x]}$:** Для любого $x \in \mathcal{O}_i$:
   $$(T v)_x = \sum_{y \in S} T_{x, y} v_y = \sum_{j=1}^r \sum_{y \in \mathcal{O}_j} T_{x, y} \tilde{v}_j = \sum_{j=1}^r \widetilde{T}_{i, j} \tilde{v}_j = (\widetilde{T} \tilde{v})_{[x]}.$$
3. **Связь норм и экстремумов:** Так как все орбиты $\mathcal{O}_i$ непусты,
   $$v_{\min} := \min_{x \in S} v_x = \min_{1 \le i \le r} \tilde{v}_i =: \tilde{v}_{\min}, \qquad v_{\max} := \max_{x \in S} v_x = \max_{1 \le i \le r} \tilde{v}_i =: \tilde{v}_{\max},$$
   $$S_v := \sum_{x \in S} v_x = \sum_{i=1}^r \sum_{x \in \mathcal{O}_i} \tilde{v}_i = \sum_{i=1}^r |\mathcal{O}_i| \tilde{v}_i.$$
4. **Перенос верхнего и нижнего сертификатов на полное пространство $S$:**
   - **Верхний сертификат:** Если $\forall i \in \{1,\dots,r\},\; Q(\widetilde{T}\tilde{v})_i \le P \tilde{v}_i$ ($P, Q \in \mathbb{N}_+$), то по пункту 2 имеем $\forall x \in S,\; Q(Tv)_x \le P v_x$. Индукцией по $t \in \mathbb{N}$ (с использованием $T \ge 0$ и $Q \ge 1$) получаем $\forall x \in S,\; Q^t(T^t v)_x \le P^t v_x$. Суммируя по всем $x \in S$ и используя $v_{\min} \mathbf{1}_S \le v$ и $T^t \ge 0$:
     $$\tilde{v}_{\min} Q^t \big(\mathbf{1}_S^\top T^t \mathbf{1}_S\big) \le Q^t \big(\mathbf{1}_S^\top T^t v\big) \le \left(\sum_{i=1}^r |\mathcal{O}_i| \tilde{v}_i\right) P^t.$$
   - **Нижний сертификат:** Если $\forall i \in \{1,\dots,r\},\; Q'(\widetilde{T}\tilde{w})_i \ge P' \tilde{w}_i$ ($\tilde{w} \in \mathbb{N}_+^r$, $P', Q' \in \mathbb{N}_+$), то по пункту 2 имеем $\forall x \in S,\; Q'(Tw)_x \ge P' w_x$. Индукцией по $t \in \mathbb{N}$ получаем $\forall x \in S,\; (Q')^t(T^t w)_x \ge (P')^t w_x$. Суммируя по всем $x \in S$ и используя $w \le \tilde{w}_{\max} \mathbf{1}_S$ и $T^t \ge 0$:
     $$\tilde{w}_{\max} (Q')^t \big(\mathbf{1}_S^\top T^t \mathbf{1}_S\big) \ge (Q')^t \big(\mathbf{1}_S^\top T^t w\big) \ge \left(\sum_{i=1}^r |\mathcal{O}_i| \tilde{w}_i\right) (P')^t.$$

---

### 6. Двухуровневая граница доверия (Two-Tier Trust Boundary) в Lean 4

Для формализации 3D-результатов в чистом Lean 4 (без Mathlib) вводится строгое разделение аксиом и верифицируемых утверждений:

1. **Tier 1 — Pure-Kernel Theorems (аксиомы только стандартного ядра: `[propext, Classical.choice, Quot.sound]`):**
   - Базовые комбинаторные определения $G(a,b,c)$, $G^{\mathrm{po}}$, $G^{\mathrm{ppo}}$, графов $P_m, C_m$ ($C_2 := K_2$), симметрии и монотонности.
   - Вся аналитико-алгебраическая часть в `Nat`: Коши–Шварц, субмультипликативность нормы Фробениуса, неравенство Бернулли, лог-выпуклость нечётных открытых слоёв, лемма `L6_gen`, Лемма Поднятия (Orbit Lifting Lemma), а также полные диагональные теоремы **3D-UB** и **3D-LB**, сформулированные в условной форме:
     $$\text{checkCert}(cert) = \mathrm{true} \implies \exists N_0,\,\forall N \ge N_0,\; A^{N^3} \le B^{N^3} G(N, N, N) \;\; (\text{и аналогично для UB}).$$
   - Доказательство корректности (`soundness`) алгоритма односайтового DP: $\mathrm{dpStepChain}(\mathrm{lift}(\tilde{v})) = T \cdot \mathrm{lift}(\tilde{v})$ через `splitDP + addW1 + mergeKV`.
   - Прямая ядерная верификация (`decide`) малых эталонных случаев ($G(1,1,1)=2$, $G(2,1,1)=3$, $G(2,2,1)=7$, $G(2,2,2)=35$, малых $F(m,n)$) и небольших 2D/3D-сертификатов.

2. **Tier 2 — Computational Certificate Checking (`native_decide` / `Lean.ofReduceBool` + независимый zero-float аудит):**
   - Применяется **исключительно** для вычисления истинности булевского предиката `checkCert cert = true` на крупномасштабных сертификатах (`Torus 6×6` с $|S| = 2\,406\,862$ и $\max_k |S_k| \ge 5{,}33\cdot 10^6$; `Slab (3,5)/(3,3) + Cyl 3×10` и `Slab (5,7)/(5,5) + Cyl 3×12`), где редукция в интерпретаторе ядра Lean физически невозможна.
   - Вся логическая связка от `checkCert cert = true` к диагональному неравенству на $G(N, N, N)$ остаётся на **Tier 1**, а `native_decide` (добавляющий лишь аксиому `Lean.ofReduceBool`) изолируется в финальных инстанцированных леммах и дополнительно перепроверяется независимым zero-float чекером на другом языке программирования (Python `int` / Rust).
