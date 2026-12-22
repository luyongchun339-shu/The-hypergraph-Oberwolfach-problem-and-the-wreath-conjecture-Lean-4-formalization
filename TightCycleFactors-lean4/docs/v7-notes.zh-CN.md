> **历史存档，只反映 v7。** 该版本的未完成清单、编译警告及审计数字均已过时。
> 当前证明范围请见[首页](../README.md)和[核验记录](verification.zh-CN.md)。

# Decomposing complete hypergraphs into tight cycle factors — Lean 4 形式化

对论文

> L. Fan, Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*

的 Lean 4 + Mathlib 形式化（约 26600 行）。全部文件均已用 `lake build` 实际编译通过；除
`Open.lean` 中集中列出的 **5 个 `sorry`**（Lemma 2.1、Lemma 2.2、Lemma 2.4(i)、Lemma 2.4(iii)、
Lemma 3.2 —— 都是论文中有编号的引理，各自的陈述均已形式化）外，工程中没有任何 `sorry`，也没有自定义
`axiom`。

> **第七轮更新：§5 的 Stage 4 与 §6（Lemma 5.1 的证明）已形式化**
> - 新增 10 个文件、约 6000 行，全部无 `sorry`、只依赖标准公理：`PermCount.lean`、`Section6Bias.lean`、
>   `Section6Swaps.lean`、`Section5Filling.lean`、`Section5Trial.lean`、`Section6Numeric.lean`、
>   `Section6Balance.lean`、`Section6Law.lean`、`Section6Exc.lean`、`Section6Mass.lean`。
> - **Stage 4**：行的 filling（把 `F_i` 的顶点映到 `V` 的置换，anchors 的像由 Stage 1–2 规定；`rowFills`）、
>   uniform / biased filling（`fillP`，偏置 `ε` 满足 `ε_{τT} = -ε_T`，`ε = 0` 即 uniform filling）、windows 与
>   anchors / letters 的结构（`upos_mem_uwin`、`bwin_eq`、`card_bdEdges`）、segments 与 middle letters
>   （`segs`、`segSys`、`edge_inv`）、exceptional windows（`excWins`）、**式 (5.8)**（`slot_mass`）。
> - **§6**：`μ_0`、`D`（式 (6.1)）；**式 (6.2)** 的两部分 `sum_Dfun_eq_zero`、`abs_Dfun_le`（显式常数
>   `Kbal k`）；**式 (6.3)–(6.5)** `exists_zeta`（用已证明的 Lemma 2.3，`r = 0`，对全部线性序取平均）；
>   **式 (6.6)** `NT_ge`；**式 (6.7)** `epsT`、`|ε_T| ≤ 1/2`；
>   **Lemma 5.1**：`Section6.lemma_5_1`（(i) 的三句话：期望恰为 `B/M_0 = Bn/C(n,k)`、exceptional windows 的
>   贡献 `≤ Kexc·(E₁+Λ)/n`、boundary windows 的贡献 `≤ B/(4M_0)`；(ii)；(iii) `2^{-5J} n^{-t} ≤ P ≤ 6^{5J} n^{-t}`）。
> - **如实说明两点**：(1) (ii) 与式 (5.8) 是用 windows 来表述的（internal encoding 的 mass = 等于 `e`、不含
>   anchor、非 exceptional 的 windows 的期望个数 `intWin`；slot 处的 encoding 的 mass = `m_σ·C(s,k-j)^{-1}`）；
>   "filling 决定的 placements" 以及 "mass `μ_f` 是含 `f` 的 placements 的期望个数" 这层与 Stage 3 的设计之间
>   的字典（Stage 4 第一段的后三句）**尚未形式化**，见第 4 节。(2) Lemma 5.1 的结论对 "`J` 充分大" 的要求
>   写成了三条显式的不等式假设（`hJ4`、`hJη`、`hJq`），对 Stage 2 的 `o(n)` 的要求写成了显式的 `E₁`、`Λ`。
> - Lemma 3.2 仍是 `sorry`（Stage 5–7 与总装未做），`sorry` 仍是 5 个。逐句对应见第 2.2 节的表
>   （"§5 Stage 4"、"§6" 各行），约定见新增的第 3.14 节。
>
> **第六轮更新：§5 的 Stage 3（设计，Lemma 2.2 的条件 (i)(ii)）已形式化**
> - 新增 2 个文件、约 2300 行，无 `sorry`、只依赖标准公理：`Section5Design.lean`、
>   `Section5Conditions.lean`。
> - **设计**：模板系统 `T5 k J simp`（`Design.lean` 意义下的 `TemplateSystem`）—— `J` 个 anchor classes、`U`
>   与 `k` 个坐标类；颜色 `P`、`S_{2k}`、`S_{5J}`、`X`、`L_j`、`R_j`；word templates 与 simplex templates；
>   **Table 1**（`HasCol`）；每个 placement 由一个 cell 与一个顶点序列给出（`placement_eq_mkPl`），它的边
>   正是 Table 1 的各行（`mem_pEdges_mkPl`）；decode（`dec5`）、internal / boundary encodings、"每个
>   `k`-子集的 encodings 个数有界"（`card_encodings_le`）；host 的辅助色边（`haux5`）。
> - **Lemma 2.2 的条件 (i)**：`auxExtension_T5`（按论文：`S_t` 的 requirements 由 (M2) 处理，`X` 的
>   requirements 恒成立）。**条件 (ii)**：`decodeInjective_T5`（按论文的四种情形：同色用式 (5.3) 的双射；
>   anchors 个数不同；`L_j` 与 `R_j`（`j < k-1`）的 anchors 所在的类不同；`L_{k-1}` 与 `R_{k-1}` 用
>   `v_1`、`v_t` 的 clones）。
> - Lemma 3.2 仍是 `sorry`（Stage 4–7 与 §6 未做），`sorry` 仍是 5 个。Stage 3 中尚未做的两小块见第 4 节
>   （"possible" 的逆方向；把 Stage 2 的 (M2) 的常数代入条件 (i)，属于总装）。
> - 逐句对应见第 2.2 节的表（"§5 Stage 3" 各行），约定见新增的第 3.13 节。
>
> **第五轮更新：§5（Lemma 3.2 的证明）的 Stage 1 与 Stage 2 已形式化**
> - 新增 8 个文件、约 3800 行，全部无 `sorry`、只依赖 Lean/Mathlib 的标准公理：`Section5Grid.lean`、
>   `Section5Units.lean`、`Section5Frame.lean`、`Section5Row.lean`、`Section5Choices.lean`、
>   `Section5Setup.lean`、`Section5Stage2.lean`、`FinProbTools.lean`。
> - **Stage 1**：retained rows（`exists_retained`，论文的"取子列 / 中位数"论证的 ε–n₀ 形式）、参数 `m`、
>   `C`、`B`（`exists_m`、`Cof`、`Cof_bounds`）、reserved rows（`exists_reserved`）、anchor classes 与 `U`、
>   pools 与 interiors、行坐标 (5.2)、blocks 与 gaps、"所有 `m` 个 block 在同一个循环序上"、boundary windows
>   的类型 `L_j`、`R_j` 与式 (5.3) 的双射、slots 及其出现次数。
> - **Stage 2**：`d_i` 与式 (5.4)–(5.6)、units 的贪心分配与 "All `m` units are distributed"、marked gaps
>   及其重定向、"The blocks and words of the sequence then form a tight cycle of the required length"、
>   exceptional pieces 的顶点数、随机选择及性质 **(M1)、(M2)**（按论文的证明由 Lemma 2.4(i)(iii) 推出）、
>   式 (5.7)。汇总定理：`Section5.stage2 : Lemma_2_4_i → Lemma_2_4_iii → …`（`Section5Stage2.lean`）。
> - **Lemma 3.2 仍然是 `Open.lean` 中的 `sorry`**：第五轮时 §5 的 Stage 3–7 与 §6（Lemma 5.1）还没有形式化
>   （其中 Stage 3 已在第六轮完成），
>   所以 `sorry` 的个数（5 个）与上一轮相同，`theorem_1_2` 等主定理的状态也没有变化。本轮的结果是
>   Lemma 3.2 的证明的前两个阶段，要等后面的阶段完成之后才会接到主定理上；在那之前，它们只是一组
>   各自经过机器验证的命题。剩余工作的清单见第 4 节。
> - 逐句对应见第 2.2 节的表（"§5 Stage 1"、"§5 Stage 2" 各行），形式化约定见新增的第 3.12 节。
> - **更正（只涉及注释与文档中的公式编号，不涉及任何定义、陈述或证明）**：本轮对照 LaTeX 源文件逐节核对了
>   公式编号，改正了以前各版中写错的几处：§2 的 swap 是式 (2.3)、相邻两点交换的恒等式是 (2.4)、
>   `Q = ∂(A) - ∂(B)` 是 (2.6)、Lemma 2.5 的权条件是 (2.7)（以前误写为 (2.2)、(2.3)、(2.4)、(2.5)）；§4
>   引用的是 (2.4)（以前误写为 (2.3)）；§8 中 Proposition 1.5 的三个式子是 (8.2)–(8.4)（以前误写为
>   (8.1)–(8.3)）。§5 的编号为：(5.1) `h_i`、(5.2) 行的指标、(5.3) `D_{L_j}`/`D_{R_j}`、(5.4) `n_i`、
>   (5.5) `γm ≤ d_i ≤ (1-γ)m`、(5.6) `h_i - n_i` 的界、(5.7) `m_σ`、(5.8) `μ_f`。
>
> **第四轮更新（历史记录）：§4（Lemma 3.1 的证明）已全部形式化**
> - 新定理（`Section4Proof.lean`，无 `sorry`，只依赖 Lean/Mathlib 的标准公理）：
>   `Section4.lemma_3_1_of_tools : Lemma_2_1 → Design.Lemma_2_2 → Lemma_2_4_i → Lemma_2_4_iii → Lemma_3_1`。
>   这正是论文 §4 所做的事：用 Lemma 2.1、Lemma 2.2、Lemma 2.4(i)(iii) 证明 Lemma 3.1。
> - 上一版的 `sorry`"§4 的概率部分"（`section4Construction`）已经消去，成为定理
>   `Section4.section4Construction_of_tools`。为此新增 8 个文件、约 4400 行：有限概率空间
>   （`FinProb.lean`）、随机集合 `I_j` 与 (R1)–(R3)（`Section4Random.lean`）、标签与 placement 的计数
>   （`Section4Count.lean`）、Lemma 2.2 的条件 (i)(ii)(iii)（`Section4Conditions.lean`）、随机分配
>   （`Section4Assign.lean`）、固定一个结果并证明 host 是随机 host 的扰动（`Section4Outcome.lean`）、
>   参数与全部数值估计（`Section4Params.lean`）、总装（`Section4Proof.lean`）。
> - **`sorry` 的个数从 2 变成了 5，但未证明的内容是减少了**：上一版的 2 个是"§4 的概率部分"（为归约
>   而写出的一个命题）与 Lemma 3.2；现在的 5 个是 §4 所引用的四条工具引理 —— Lemma 2.1、2.2、2.4(i)、
>   2.4(iii)（论文在 §2、§9 中证明它们）—— 与 Lemma 3.2。Lemma 3.1 现在只依赖这四条工具引理。
> - **有一处陈述在形式上被改动**：`PackTriple`（Lemma 2.1 中的三元组）的顶点集与因子列表的指标集，
>   由 `Fin N`、`Fin m` 改为任意有限类型 `W`、`J`（`N = |W|`，`m = |J|`），因为 §4 要对 `V ∖ I_j`
>   上的图应用 Lemma 2.1。内容没有变化。`Lemma_3_1`、`Design.Lemma_2_2`、`Lemma_2_4_*` 的陈述没有改动。
> - 这四条工具引理的**陈述**现在是 Lemma 3.1 的全部假设，**请对照原文复核**（第 3.9 节）。

> **第三轮更新（历史记录；其中"剩下的 `sorry`"已被第四轮解决）：§4 的确定性部分**
> - Lemma 3.1 不再是一个整体的 `sorry`：`Section4.lemma_3_1_of_construction :
>   Section4Construction → Lemma_3_1` 已完整证明。
> - 其中包括 **integer span 条件的验证**（`Section4Span.lean`：每个 overlap 为 `max{0, 2k-b}` 的
>   swap 都来自交换模板循环序中两个相邻顶点；再用 Lemma 2.3(iv)）和**最后一段的拼装**
>   （`Section4Assembly.lean`：由 host 的设计分解和各个 packing 得到 `H` 的因子分解）。
> - 剩下的 `sorry` 是 §4 的**概率部分**，其结论被写成一个精确命题 `Section4Construction`
>   （`Section4.lean`）：选行、随机集合 `I_j` 与 (R1)–(R3)、条件 (i)(iii)、随机 host、对 Lemma 2.1
>   与 2.2 的调用。
> - `Design.lean` 的模板系统改为使用任意有限类型（原来是编号的 `Fin`），以便直接写出 §4 的设计。

> **第二轮更新（历史记录；当前状态以上面的第四轮更新和第 1 节为准）**
> - **Proposition 1.4 现在完全证明**：新文件 `Section8c.lean` 形式化了构造步骤（贪心选取满足 (8.1)
>   的圈 `Q_{S,x}`；"坏块最少的划分 + 一阶矩论证"把每个圈扩成因子），原来的第 3 个 `sorry` 已消去。
> - **Lemma 2.5 (Random greedy choice) 完整证明**：新文件 `Greedy.lean`（定量形式与渐近形式）。
> - **Lemma 2.1、2.2、2.4、9.3 的陈述**已形式化（仅陈述，未证明）：新文件 `Design.lean`
>   （templates / placements / hosts / lines / clones / requirements / random host 整套设定）与
>   `Section2Statements.lean`。
> - 仍未形式化：§4（Lemma 3.1 的证明）、§5–§6（Lemma 3.2 的证明，含 Lemma 5.1 的陈述与证明）、
>   §9（由 Thm 9.1、9.2 推出 Lemma 2.1、9.3、2.2）以及 Lemma 2.4 的证明。详见第 1、4 节。

- Lean：`leanprover/lean4:v4.37.1`（见 `lean-toolchain`）
- Mathlib：`v4.37.1`（见 `lakefile.toml` / `lake-manifest.json`）

## 构建

```bash
lake exe cache get   # 下载 Mathlib 预编译缓存（强烈建议，否则要从源码编译 Mathlib）
lake build           # 预期输出：只有 Open.lean 的 5 条 "declaration uses `sorry`" 警告
lake env lean scripts/Audit.lean   # 公理审计（#print axioms），结果见本文第 5 节
```

---

## 1. 总体状态（请先读这一节）

论文的逻辑结构是

```
Ehard–Joos 定理 (Thm 9.1) ─► Lemma 2.1 (Packing) ─┐
Keevash 定理 (Thm 9.2) ─► Lemma 9.3 ─► Lemma 2.2 ─┼─► Lemma 3.1 (§4) ─┐
Lemma 2.3 / 2.4 / 2.5, Lemma 5.1 (§6) ────────────┴─► Lemma 3.2 (§5) ─┴─► Theorem 1.2 (§3)
                                                                            │
                                    Theorem 1.1 (§7) ◄──────────────────────┤
                 [RRS] ─► Corollary 1.3 (§7) ◄──────────────────────────────┘
Proposition 1.4, Proposition 1.5 (§8)：独立
```

### 已完整证明（机器验证，无 sorry，只用 Lean/Mathlib 标准公理）

| 论文中的内容 | 形式化结论 |
|---|---|
| §3：Theorem 1.2 的证明（归约到两条引理） | `Lemma 3.1 → Lemma 3.2 → Theorem 1.2` |
| §4：Lemma 3.1 的证明（全部：概率部分 + integer span 条件 + 最后一段的拼装） | `Lemma 2.1 → Lemma 2.2 → Lemma 2.4(i) → Lemma 2.4(iii) → Lemma 3.1` |
| §5：Lemma 3.2 的证明的 **Stage 1、Stage 2、Stage 3**（后续的 Stage 5–7 未完成，所以尚未接到 Lemma 3.2 上） | Stage 1 的各条结论无条件成立；Stage 2 的结论：`Lemma 2.4(i) → Lemma 2.4(iii) → `（存在满足 (M1)、(M2) 等性质的选择），即 `Section5.stage2`；Stage 3：设计 `T5`、条件 (i)（`(M2) → AuxExtension`，`auxExtension_T5`）与条件 (ii)（`decodeInjective_T5`，无条件） |
| §5 **Stage 4** 与 **§6：Lemma 5.1 的证明**（第七轮） | `Section6.lemma_5_1`（不依赖任何未证明的引理：假设只是 Stage 1–2 的输出，即 `RowsOK` 等，见第 3.14 节；证明用到已证明的 Lemma 2.3）；式 (6.2)、(6.5)、(6.6)、(6.7)、(5.8) 各为一条定理。mass 与 placements 的字典未做（见第 4 节） |
| §7：Theorem 1.1 的证明 | `Theorem 1.2 → Theorem 1.1` |
| §7：Corollary 1.3 的证明 | `Theorem 1.2 → [RRS 定理] → Corollary 1.3` |
| §8：Proposition 1.5 | 无条件成立 |
| §8：Proposition 1.4 | 无条件成立（含构造步骤） |
| §2：Lemma 2.3 (Exchange) 的 (i)–(iv) | 无条件成立 |
| §2：Lemma 2.5 (Random greedy choice) | 无条件成立（定量形式 + 渐近形式） |
| §1：引言中 `k = 3`、`n = 2^d` 的例子（`F_U` 构成分解；替换后不可分解） | 无条件成立 |
| §1、§2：式 (1.1)、(2.1)、"因子是 k-正则的且有 n 条边"、wreath 的各条性质、Bailey–Stevens / Ehard–Joos 猜想作为推论等 | 见第 2 节的表 |

### 没有形式化证明的部分（如实集中在 `Open.lean`，各一个 `sorry`）

1. **`lemma_2_1`：Lemma 2.1 (Packing)**（论文的证明在 §9：由 Ehard–Joos 定理 Thm 9.1 与 Lemma 2.4(i)）
2. **`lemma_2_2`：Lemma 2.2 (Completion)**（§9：由 Lemma 9.3〔来自 Keevash 定理 Thm 9.2〕与 Lemma 2.4）
3. **`lemma_2_4_i`：Lemma 2.4(i)**（§2：由 bounded differences 不等式）
4. **`lemma_2_4_iii`：Lemma 2.4(iii)**（§2：由 Lemma 2.4(i)、(ii)）
5. **`lemma_3_2`：Lemma 3.2**（证明即论文 §5、§6，含 Lemma 5.1；其中 §5 的 Stage 1–4 与 §6 已在第五、六、
   七轮形式化，Stage 5–7 与总装尚未形式化）

前四条是 §4 引用的工具；**Lemma 3.1 由它们推出，这一步（即论文 §4 的全部内容）已完整证明**
（`Section4.lemma_3_1_of_tools`）。

各条工具引理目前的状态：

| 工具 | 状态 |
|---|---|
| Lemma 2.3 (Exchange)、Lemma 2.5 (Random greedy choice) | ✅ 已完整证明 |
| Lemma 2.1 (Packing)、Lemma 2.2 (Completion)、Lemma 2.4(i)、Lemma 2.4(iii) | 🟡 陈述已形式化（`Section2Statements.lean`、`Design.lean`），证明是 `Open.lean` 中的 `sorry`；它们作为假设被 Lemma 3.1 的证明使用 |
| Lemma 2.4(ii)、Lemma 9.3 (Design criterion) | 📄 只有陈述，没有证明；没有被任何证明使用 |
| Thm 9.1 (Ehard–Joos)、Thm 9.2 (Keevash) | 📄 只有陈述的转写（`Section9.lean`），外部引用结果 |
| Lemma 5.1 | ✅ 已证明（`Section6.lemma_5_1`，第七轮；(ii) 用 windows 表述，见第 3.14 节） |

因此：`Main.lean` 中的 `theorem_1_1`、`theorem_1_2`、`corollary_1_3` 依赖 `sorryAx`（来源恰好是上面
5 条）。**也就是说，本工程并不是这篇论文的完整形式化证明**：尚未形式化的是 §5 的 Stage 5–7 与 Lemma 3.2
的总装、§9（由 Ehard–Joos 定理、Keevash 定理推出 Lemma 2.1、2.2）以及 Lemma 2.4 的证明；已完成的是全部定义
与主要陈述、§3、**§4**、§7、§8 的全部证明、**§5 的 Stage 1–4**、**§6（Lemma 5.1）**、Lemma 2.3 与 2.5，以及
所有自包含的组合论证。

**关于这几条没有证明的引理的陈述，请特别注意：** 它们在论文中都是渐近表述，形式化时必须把 `o(·)`、
`Θ(·)`、"with high probability"、"ξ tends to 0 sufficiently slowly" 等展开成带显式常数和量词顺序的
陈述（约定见第 3.9 节）。§4 的证明实际使用了 Lemma 2.1、2.2、2.4(i)、2.4(iii) 的这些陈述，这说明它们
**足够强**（足以完成 §4 的论证）；但没有任何证明能说明它们**不过强**（即确实是论文所证明的结论）。
如果其中某条陈述比论文的引理更强，那么 `lemma_3_1_of_tools` 虽然仍是被机器验证的蕴含式，其假设却不是
论文提供的。所以这四条陈述是全工程中最需要作者对照原文复核的部分。

---

## 2. 文件与论文的逐条对应

| 文件 | 对应论文 | 内容 |
|---|---|---|
| `Basic.lean` | §1 的定义、§2 的记号 | 全部基本定义 |
| `Lemmas.lean` | §1、§2 中不加证明使用的基本事实 | 度、完全 k-图、紧圈、因子的基本引理 |
| `Statements.lean` | §1、§3 | 各主要结论的形式化**陈述**（`def … : Prop`） |
| `Section1.lean` | §1 | 可分解的必要条件；例子的后半（奇偶性障碍） |
| `Section1Example.lean` | §1 | 例子的前半（因子 `F_U` 构成分解）及完整例子 |
| `Exchange.lean` | §2，式 (2.3)–(2.6)，Lemma 2.3 | swap 与 Exchange 引理 |
| `Greedy.lean` | §2，Lemma 2.5 | 顺序随机赋值过程；Lemma 2.5 的陈述与完整证明 |
| `Design.lean` | §2（Lemma 2.2 之前的两段设定）、Lemma 2.2、Lemma 9.3 | 设计框架的全部定义；两条引理的**陈述** |
| `Section2Statements.lean` | §2，式 (2.2)，Lemma 2.1、Lemma 2.4 | 两条引理的**陈述**（`PackTriple` 本轮改为任意有限类型）；`w_n = 1/M₀` |
| `Section3.lean` | §3 | Theorem 1.2 的证明（由 Lemma 3.1、3.2） |
| `Section4Design.lean` | §4 "We now describe the design" | §4 的模板系统 `T4`、顶点集 `U4`、placement 的参数化、`P` 边 / `X` 边、host |
| `Section4Span.lean` | §4 "It remains to verify the integer span condition" 两段 | integer span 条件的完整验证 |
| `Section4Assembly.lean` | §4 最后一段 | 由设计分解与 packing 得到 `H` 的因子分解 |
| `Section4.lean` | §4 | 概率部分的结论 `Section4Construction`（由 `Section4Proof.lean` 证明）；`Section4Construction → Lemma_3_1` |
| `FinProb.lean` | §4 中的随机选择 | 有限乘积概率空间 `μ q`；方体公式 `μ_box`；坐标相互独立 `iIndepFun_coord` |
| `Section4Random.lean` | §4 "For `j ∈ Z_T`, let `I_j` be a uniformly random `u`-subset …"，(R1)–(R3) | 满足 (R1)–(R3) 的集合 `I_j` 存在（由 Lemma 2.4(i)(iii)） |
| `Section4Count.lean` | §4 关于标签的三句话；placement 的个数 | `label`；每个标签恰有 `B/T` 行；过一个顶点 / 以 `e` 为 window 的循环序的个数；权 `u/(b(u)_b)` |
| `Section4Conditions.lean` | §4 "We verify conditions (i) and (ii) … and prepare condition (iii)" 一段 | Lemma 2.2 的设定与条件 (i)(ii)(iii) |
| `Section4Assign.lean` | §4 "We next choose the host at random …"、"For every index `j`, the edges of `H` which are assigned to `j` form a random subgraph …" | 随机分配；它给出 Lemma 2.1 意义下的随机子图与 Lemma 2.2 意义下的随机选择 |
| `Section4Outcome.lean` | §4 "We fix an outcome of the random assignment …" 一段；`F'_r` | 由一个好的结果得到 `Section4Construction` 的数据（扰动估计） |
| `Section4Params.lean` | §4 的参数 `T, m, B, u`；式 (3.1)、(4.1)；各处的 `O(1)`、`Ω(1)`、`Θ(·)` | 全部数值估计 |
| `Section4Proof.lean` | §4 | 总装：`Lemma_2_1 → Lemma_2_2 → Lemma_2_4_i → Lemma_2_4_iii → Section4Construction`，以及 `lemma_3_1_of_tools` |
| `FinProbTools.lean` | Lemma 2.4(i)(iii) 在乘积空间 `μ q` 上的两个推论 | `coord_events_concentration`（由不同坐标决定的事件的发生个数的集中）、`coord_tests_bound`（"tests" 的通过个数）；供 §5 使用 |
| `Section5Grid.lean` | §5 Stage 1 自 "The construction below involves a partition of the vertex set …" 起的全部内容；Stage 2 中 cell 与 line of cells 的定义 | pools 与 interiors、行坐标 (5.2) 与 `𝓑_a`、blocks、gaps、循环序、boundary windows 的类型、式 (5.3)、slots、cells 与 lines |
| `Section5Units.lean` | §5 Stage 2 "Beginning with the chosen block, we go through the units … All `m` units are distributed in this way"；"Consider a cycle which receives a nonempty sequence of units …" | units 的贪心分配（抽象形式 `Distr`）、"All `m` units are distributed"、marked gap（`IsLast`）、重定向（`next`） |
| `Section5Frame.lean` | §5 Stage 2 "The blocks and words of the sequence then form a tight cycle of the required length"；exceptional pieces | 行的骨架：unit 的各个位置在 `F_i` 中对应的顶点（`upos`）、行的边集按 units 的分解、windows 的分类、exceptional pieces 的顶点数 |
| `Section5Row.lean` | §5 Stage 2 "The words in the chosen gaps have `5J` letters, the other words have `2k` letters …"；式 (5.4) 中的 `n_i` | `t_i(z)`、unit 的长度、行的 units、marked gaps 作为两个随机选择的函数（`rowMarked`）及其平移等变性 |
| `Section5Choices.lean` | §5 Stage 2 的随机选择、(M1)、(M2) 及其证明、式 (5.7) | `qRow`、`M1_event`、`M2_event`、`exists_choices`、`mslot`、`mslot_le`、`le_mslot` |
| `Section5Setup.lean` | §5 Stage 1 第一、二段（retained rows、`s_i`、`ν_i`、式 (5.1)）、参数 `m`、`C`、`B`、reserved rows；Stage 2 的 `d_i` 与式 (5.4)–(5.6) | `exists_retained`、`exists_m`、`Cof_bounds`、`exists_reserved`、`dOf`、`dOf_spec`、`dOf_bounds` |
| `Section5Stage2.lean` | §5 Stage 2 的结论 | 汇总定理 `stage2` |
| `Section5Design.lean` | §5 Stage 3 "We describe the design …"、Table 1、simplex templates、"We next describe the encodings …" | 模板系统 `T5`、顶点集 `U5` 与类 `cl5`、placements（`mkPl`、`placement_eq_mkPl`）、各色的边（`sE`、`xE`、`pE`、`bE`）、`mem_pEdges_mkPl`、decode `dec5`、encodings 的个数、possible 的边、各类的大小 |
| `Section5Conditions.lean` | §5 Stage 3 "The edges of auxiliary colours of the host are as follows …"；"Conditions (i) and (ii) of Lemma 2.2 can be verified at this point …" | host 的辅助色边 `haux5`；`req_image`（requirement 的 clones 的像）；条件 (i) `auxExtension_T5`；条件 (ii) `decodeInjective_T5`；`M2_finset` |
| `PermCount.lean` | §5 Stage 4、§6 中不加说明使用的 "uniformly random bijection" 的基本事实 | 取定若干点的像的置换个数 `(n-|S|)!`（`card_perm_extending`、`card_perm_tuple`）；均匀随机双射把一个集合映成等可能的集合（`card_fill_image`） |
| `Section6Bias.lean` | §5 Stage 4 "we divide … into *segments* … we resample the order of the two middle letters independently in each segment"；§6 "In the uniform filling, the letters of a segment … form every sequence … with probability `1/(s)_{2k}`"、式 (6.7) 之后关于 windows 与 words 的几句 | 一行的 biased filling 的抽象形式：`fills`、`SegSys`、`biasW`；`sum_bias_sdiff`（"All positions outside the middle pairs retain their joint distribution"）、`sum_fills_biasW`（概率和为 1）、`sum_bias_window_inv`、`sum_bias_windows`、`sum_bias_word`；uniform filling 下一个 window 的分布（`card_window_le`、`card_window_eq`、`card_free_window`） |
| `Section6Swaps.lean` | §6 式 (6.3)、(6.4)、(6.5) | `sortBy`、`rep`（四元组对应的序列）、`swap_eq_halves`（`Q = C(T) - C(τT)`）、`zetaOrd`（`ζ'`）、`exists_zeta`（式 (6.5)） |
| `Section5Filling.lean` | §5 Stage 4 第一段（anchors、其余 `s` 个顶点、exceptional windows）与第二段（segments、middle letters、"the exceptional windows and the boundary windows are unchanged"） | 一行的 windows 相对于 anchors / segments / exceptional pieces 的结构：`upos_mem_uwin`、`uwin_inj`、`sum_edges`、`ancSrc`、`ancMap`、`bwin`（boundary windows）、`card_bdEdges`、`segs`、`segSys`、`edge_inv`、`bwin_inv`、`excWins`、`excWin_inv`、`card_excVerts`、`sum_letters_add`、`sum_bias_word_row` |
| `Section5Trial.lean` | §5 Stage 4 "In the *uniform filling*, these `s` vertices are mapped to `I_g` by a uniformly random bijection, independently for all reserved rows"；§6 中关于 slots 的计数 | `rowAnc`（anchors 在 `V` 中的位置）、`rowFills`、`fillP`（biased filling 的概率）、`winCount`；`bwTgt_row`（boundary window 的 anchors 是一个 slot 的 anchors）、`zOf_inj`（"the redirection of the marked gaps plays no role"）、`zOf_mem_marked`、`card_slot_triples_le`；`row_unif_windows`、`row_bd_le`；`sum_prod_mul_sum`（各行独立时期望的可加性） |
| `Section6Numeric.lean` | §6 式 (6.2) 第二部分中的两处数值估计 | `main_term_le`、`bd_term_le`（显式常数） |
| `Section6Balance.lean` | §6 式 (6.1)、(6.2) | `RowsOK`（Stage 1–2 之后对 reserved rows 的常设假设）、`expWin`、`mu0`、`Dfun`、`bdWin`；`sum_Dfun_eq_zero`、`expWin_zero_eq`、`bdWin_zero_le`、`abs_Dfun_le` |
| `Section6Law.lean` | §6 式 (6.6)、(6.7)，Lemma 5.1 的 (i)（主体与 boundary windows）、(iii) | `NT`、`NT_ge`、`epsT`、`abs_epsT_le`、`expWin_eq`、`expWin_epsT`、`bdWin_bias_eq`、`bdWin_le_quarter`、`word_prob`、`exists_biased_filling` |
| `Section6Exc.lean` | §6 最后两段中关于 exceptional windows 的部分（Lemma 5.1 (i) 的 "The exceptional windows contribute `o(1)`"） | `excWin`、`excWin_bias_eq`、`excWin_le` |
| `Section6Mass.lean` | §5 Stage 4 式 (5.8) 及其后两句；§6 最后一段（Lemma 5.1 (ii)）；Lemma 5.1 的汇总 | `intWin`、`intWin_ge`、`slotUnit`、`prob_bwLet`、`slot_mass`（式 (5.8)）、`slot_mass_ge`、**`lemma_5_1`** |
| `Wreath.lean` | §1 中关于 wreath 的论断 | wreath 的算术与结构 |
| `Section7a.lean` | §7 前半 | Theorem 1.1 的证明 |
| `Section7b.lean` | §7 后半 | Corollary 1.3 的证明 |
| `Section8a.lean` | §8 前半 | Proposition 1.4：`n` 的选取与可容许性、最后一段障碍论证、构造步骤的陈述 |
| `Section8c.lean` | §8 前半 | Proposition 1.4 的构造步骤（圈 `Q_{S,x}`、性质 (8.1)、扩成因子）与 `proposition_1_4` |
| `Section8b.lean` | §8 后半 | Proposition 1.5（完整） |
| `Consequences.lean` | §1 中的评注 | Bailey–Stevens、Ehard–Joos 猜想等推论 |
| `Section9.lean` | §9 | Thm 9.1、Thm 9.2 的陈述（转写） |
| `Open.lean` | — | **唯一含 `sorry` 的文件** |
| `Main.lean` | — | 汇总 |
| `scripts/Audit.lean` | — | 公理审计脚本 |

### 2.1 定义（`Basic.lean`）

| 论文 | Lean |
|---|---|
| k-graph（与其边集等同，§2） | `Finset (Finset V)` + `IsKGraph k H` |
| `K_n^{(k)}` | `completeKGraph k V` |
| 度 `d_H(S)`、`d_H(v)` | `degree H S`、`degree H {v}` |
| r-regular | `IsRegular H r` |
| 最小余度 `δ_{k-1}(H)` | `minCodegree k H` |
| `Δ_{k-1}(H)`（§2） | `maxCodegree k H` |
| 补图 `\overline H`（§2） | `kCompl k H` |
| window（§2） | `cycWindow k c x`，其中 `c : ZMod t → V` 是循环序 |
| tight cycle、长度 `t`、`C_t^{(k)}` | `IsTightCycleOfLength k t C`、`IsTightCycle k C`、`cycEdges k c` |
| tight Hamilton cycle | `IsTightHamiltonCycle k C`；`hamFactor`（`Wreath.lean`） |
| tight cycle factor | 结构体 `TightCycleFactor k V`（字段：`numCycles`、`len`、`le_len`、`cyc`、`bijective`），边集 `F.edges` |
| `h(F)` | `F.h`（`h_eq_card_filter`：它确实等于落在长度 `≥ k+2` 的圈上的顶点数） |
| copy、packing、decomposition | `IsCopy`、`IsPacking`、`IsDecomposition`、`HasFactorDecomposition` |
| decomposition into tight cycles | `HasTightCycleDecomposition k H` |
| tight Hamilton decomposition | `HasTightHamiltonDecomposition k H` |
| admissible、`M₀`（式 (1.1)） | `Admissible k n`、`M₀ k n` |
| wreath | `wreathEdges k c`、`IsWreath k W`、`HasWreathDecomposition k H` |
| swap `Q(A,a,b,B)`（式 (2.3)）、overlap | `Exchange.Quad.swap`、`Exchange.Quad.IsValid k r` |

### 2.2 陈述与证明

状态记号：✅ 完整证明（无 sorry；"相对于 X"表示 X 是定理的显式假设）；🟡 有形式化陈述，证明为
`Open.lean` 中的 `sorry`；📄 仅转写陈述（未被使用）；❌ 未形式化。

| 论文 | Lean 声明 | 文件 | 状态 |
|---|---|---|---|
| **Theorem 1.1** | 陈述 `Theorem_1_1`；`theorem_1_1_of_theorem_1_2 : Theorem_1_2 → Theorem_1_1` | `Statements` / `Section7a` | ✅（相对于 Thm 1.2） |
| **Theorem 1.2** | 陈述 `Theorem_1_2`；`theorem_1_2_of_lemmas : Lemma_3_1 → Lemma_3_2 → Theorem_1_2` | `Statements` / `Section3` | ✅（相对于 Lemma 3.1、3.2） |
| **Corollary 1.3** | 陈述 `Corollary_1_3`；`corollary_1_3_of_theorem_1_2 : Theorem_1_2 → RRS_Theorem → Corollary_1_3` | `Statements` / `Section7b` | ✅（相对于 Thm 1.2 与 [RRS]） |
| **Proposition 1.4** | 陈述 `Proposition_1_4`；`proposition_1_4 : Proposition_1_4` | `Statements` / `Section8c` | ✅ |
| Prop 1.4：圈 `Q_{S,x}` 的形状（"其余每个 window 至少有两个点在 `e` 外"） | `exists_cyclic_order`、`window_zero_eq`、`exists_two_outside` | `Section8c` | ✅ |
| Prop 1.4：贪心选取 further vertices，性质 (8.1) | `exists_further_step`、`exists_further_sets` | `Section8c` | ✅ |
| Prop 1.4："the cycles are pairwise edge-disjoint" | `exists_cycles` | `Section8c` | ✅ |
| Prop 1.4："坏块最少的划分"与随机选 `t-1` 个块的期望论证 | `exists_good_partition`（`badRows`、`Captured`） | `Section8c` | ✅ |
| Prop 1.4：把圈扩成因子、全部构造 | `exists_extension`、`exists_blocking_factors`、`prop14Construction` | `Section8c` | ✅ |
| Prop 1.4："when `q` is large" 的两个数值条件 | `prop14_numeric`、`two_mul_le_factorial`（`q₀` 是显式的） | `Section8c` | ✅ |
| **Proposition 1.5** | `proposition_1_5 : Proposition_1_5` | `Section8b` | ✅ |
| 式 (1.1) | `mul_choose_pred`、`Admissible.mul_M₀`、`Admissible.k_mul_M₀` | `Lemmas` | ✅ |
| "分解存在仅当 `n ∣ C(n,k)`，且恰有 `M₀` 个因子" | `admissible_of_hasFactorDecomposition` | `Section1` | ✅ |
| 例子前半：`F_U` 构成 `K_n^{(3)}` 的分解，`n` 可容许 | `ExampleFU.isDecomposition_FU`、`ExampleFU.hasFactorDecomposition_FU`、`ExampleFU.admissible_of_char_two`、`ExampleFU.example_F2d` | `Section1Example` | ✅ |
| 例子后半：把两个 4-圈换成一个 8-圈后不可分解 | `example_no_decomposition`、`ExampleFU.example_F2d_no_decomposition` | `Section1` / `Section1Example` | ✅ |
| "`C^{(k)}_{k+1}` 是 `k+1` 个点上的完全 k-图" | `cycEdges_succ_eq_powersetCard` | `Consequences` | ✅ |
| "因子有 `n` 条边"、"因子是 k-正则的" | `TightCycleFactor.card_edges`、`.isRegular_edges` | `Lemmas` | ✅ |
| "`k-1` 个点至多落在因子的 `k` 条边中" | `TightCycleFactor.degree_edges_le` | `Lemmas` | ✅ |
| wreath："每个点恰在 `k/g` 条边中" | `degree_wreathEdges_singleton`、`IsWreath.degree_singleton` | `Wreath` | ✅ |
| "Hamilton 紧圈按 `j mod g` 分裂为 `g` 个 wreath" | `biUnion_wreathEdges_shiftOrder`、`disjoint_wreathEdges_shiftOrder`、`isWreathFamily_cycEdges` | `Wreath` | ✅ |
| "`k ∣ n` 时 wreath 是完美匹配；`g = 1` 时是 Hamilton 紧圈" | `IsWreath.isRegular_one_of_dvd`、`wreathEdges_eq_cycEdges_of_coprime` | `Consequences` | ✅ |
| Thm 1.1(i) ⟹ Bailey–Stevens 猜想（大 n） | `bailey_stevens_of_theorem_1_1` | `Consequences` | ✅ |
| Thm 1.1(i) ⟹ Ehard–Joos 猜想（大 n） | `ehard_joos_of_theorem_1_1` | `Consequences` | ✅ |
| Thm 1.2 之后的评注（`h(F) ≥ βn` 时可分解为 `F` 的拷贝） | `decomposition_into_copies_of_theorem_1_2` | `Consequences` | ✅ |
| 式 (2.1) | `minCodegree_add_maxCodegree_kCompl`（逐点形式：`degree_add_degree_kCompl`） | `Lemmas` | ✅ |
| 式 (2.3)、(2.4)、(2.6) | `Exchange.Quad.swap`、`Exchange.exchange_identity`、`Exchange.swap_eq_bd_sub` | `Exchange` | ✅ |
| 式 (2.2) 及 "`w_n = 1/M₀`" | `wN`、`wN_eq_one_div_M₀` | `Section2Statements` | ✅ |
| Lemma 2.1 (Packing) | 陈述 `Lemma_2_1`（`PackTriple`、`IsRandomSubgraph`）；`lemma_2_1`（sorry） | `Section2Statements` / `Open` | 🟡 |
| §2 的设计框架（template、placement、possible、host、allowed、decomposition、edge vector、integer span、auxiliary/main、decode、encoding、random host、line、clone、requirement） | `Design.TemplateSystem` 及其下的 `Placement`、`pEdges`、`Possible`、`IsHost`、`Allowed`、`IsDecompositionOf`、`edgeVec`、`placementLattice`、`IntegerSpan`、`line`、`Perturbed`、`Clone`、`Requirement`、`encodings`、`RandomHostSetting`、`IsRandomSelection`、`randomHost` | `Design` | 定义 |
| Lemma 2.2 (Completion) | 陈述 `Design.Lemma_2_2`（条件 (i)(ii)(iii) = `AuxExtension`、`DecodeInjective`、`WeightCondition`）；`lemma_2_2`（sorry） | `Design` / `Open` | 🟡 |
| **Lemma 2.3 (Exchange)** (i)(ii) | `Exchange.lemma_2_3_i_ii` | `Exchange` | ✅ |
| Lemma 2.3 (iii) | `Exchange.lemma_2_3_i_ii_iii` | `Exchange` | ✅ |
| Lemma 2.3 (iv) | `Exchange.lemma_2_3_iv` | `Exchange` | ✅ |
| Lemma 2.4 (Concentration) (i)、(iii) | 陈述 `Lemma_2_4_i`、`Lemma_2_4_iii`；`lemma_2_4_i`、`lemma_2_4_iii`（sorry） | `Section2Statements` / `Open` | 🟡 |
| Lemma 2.4 (ii) | 陈述 `Lemma_2_4_ii` | `Section2Statements` | 📄 |
| **Lemma 2.5 (Random greedy choice)** | `Greedy.lemma_2_5`（渐近形式）、`Greedy.lemma_2_5_quantitative`（对每个 `t`：至少 `2W + k²t` 个事件发生的概率 `≤ 2^{-t}`） | `Greedy` | ✅ |
| Lemma 2.5 的证明各步 | `Greedy.sum_seqProb`（概率和为 1）、`sum_agrees_le`（"`d` 个变量取给定值的概率 `≤ (3/n)^d`"）、`sum_all_occur_le`、`expected_goodSeq_le`（期望 `≤ W^t`）、`pow_le_card_goodSeq`（"多于 `(2W)^t` 个序列"） | `Greedy` | ✅ |
| **Lemma 3.1** | 陈述 `Lemma_3_1`；`Section4.lemma_3_1_of_tools : Lemma_2_1 → Design.Lemma_2_2 → Lemma_2_4_i → Lemma_2_4_iii → Lemma_3_1` | `Statements` / `Section4Proof` | ✅（相对于 Lemma 2.1、2.2、2.4(i)(iii)） |
| §4 "Let `T = ⌈log² n⌉`, and let `m` be the largest multiple of `T` such that `B = m^{k-1}` satisfies `B ≤ ηM/2`. Then `m = Θ(n)` by (3.1)" | `exists_m`、`c₁_bound`；式 (3.1)：`edge_count_bounds` | `Section4Params` | ✅ |
| §4 "We choose `B` rows `i` such that `F_i` has at least `ηn` vertices on cycles of length `b`, and we index them by the elements of `Z_m^{k-1}`" | `section4Construction_of_tools` 中的 `rows`（单射 `(Fin (k-1) → Fin m) → ι`） | `Section4Proof` | ✅ |
| §4 标签："The label `ℓ(r)` … every element of `Z_T` is the label for exactly `m/T` values of the remaining coordinate … every label is received by exactly `B/T` chosen rows" | `label`、`label_update`、`card_filter_natCast_eq`、`card_label_eq`、`card_rows_label` | `Section4Count` | ✅ |
| §4 "Let `u = b⌊ηn/(2b)⌋` … we reserve `u/b` cycles of length `b` …, and we write `F'_r` for the factor on `n-u` vertices which consists of the other cycles" | `u_bounds`；`exists_subfactor` | `Section4Params` / `Section4Outcome` | ✅ |
| §4 随机集合 `I_j`；(R1)（由 Lemma 2.4(i)）、(R2)(R3)（由 Lemma 2.4(iii)）、union bound；"We fix sets `I_j` with these three properties" | `qU`、`qU_mass_subset`、`qU_mass_disjoint`、`count_concentration`、`tests_bound`、`exists_reserved_sets` | `Section4Random` | ✅（相对于 Lemma 2.4(i)(iii)） |
| §4 式 (4.1)；"since `B w_u = O(1)` and `B w_{n-u} = O(1)`"；"`W(e) = Ω(1)`" | `mul_wN_le`、`le_mul_wN`、`choose_le_mul_choose`、`main_estimate`、`param_estimates` | `Section4Params` | ✅ |
| §4 条件 (i)（由 (R2)、(R3)） | `auxExtension_T4`（`xReq_clones`、`xReq_edge`） | `Section4Conditions` | ✅ |
| §4 条件 (ii)："distinct windows of injectively placed clones are distinct subsets of `V`" | `decodeInjective_T4` | `Section4Conditions` | ✅ |
| §4 条件 (iii)：权 `u/(b(u)_b)`，"of the required order `n^{1-b}`" | `wt4`、`wt4_bounds`、`zpow_T4` | `Section4Count` / `Section4Params` | ✅ |
| §4 "An edge of colour `X` lies in `b(u-1)_{b-1}` such placements, so the weights … sum to `1`" | `card_cycles_through`、`wt4_mul_through`、`auxWeightSum_xE` | `Section4Count` / `Section4Conditions` | ✅ |
| §4 "The edge of colour `P` on `e` lies in `b k! (u-k)_{b-k}` such placements with row `r`, whose weights sum to `w_u`. There are `(B/T)a_e` such rows `r`. Hence … sum to `W(e)`" | `card_cycles_window`、`wt4_mul_window`、`auxWeightSum_pE`、`weightCondition_T4` | `Section4Count` / `Section4Conditions` | ✅ |
| §4 随机分配，式 (4.2)；"the probabilities of the indices `j` with `e ⊆ V_j` sum to … `= 1 - W(e) + o(1)`. Since `W(e) = Ω(1)`, this sum is less than `1` when `n` is large, so the random assignment is well defined"；式 (4.3) | `asgP`、`asgDist`、`asgDist_none`；`prob_estimates`、`assign_estimates` | `Section4Assign` / `Section4Params` | ✅ |
| §4 "In the random host, the edges of colour `P` are those on the members of `R`. Thus, condition (iii) of Lemma 2.2 holds by (4.3), and the lemma applies to this random host" | `sel4`、`isRandomSelection_sel4`、`mem_randomHost`、`randomHostSetting_T4` | `Section4Assign` / `Section4Conditions` | ✅ |
| §4 "For every index `j`, the edges of `H` which are assigned to `j` form a random subgraph of the subgraph of `H` induced by `V_j`, in which every edge is retained with probability `p_j`" | `XS`、`GL`、`XL`、`prob_assigned_eq`、`isRandomSubgraph_XS`、`isRandomSubgraph_XL` | `Section4Assign` | ✅ |
| §4 "`p_* = Θ(1)` and `p_j = Θ(1/T)` …, and the complement of the subgraph of `H` induced by `V_j` has maximum codegree `o(n)`. Hence, Lemma 2.1 applies to these `T+1` packings" | `rho_bounds`、`isKGraph_GL`、`maxCodegree_kCompl_GL_le`；`section4Construction_of_tools` 中对 `Lemma_2_1` 的调用 | `Section4Params` / `Section4Outcome` / `Section4Proof` | ✅ |
| §4 "We fix an outcome of the random assignment … This changes `o(n)` edges on every line … precisely the edges of `H` outside the packings" | `construction_of_outcome` | `Section4Outcome` | ✅ |
| §4 概率部分的总装 | `Section4.section4Construction_of_tools : Lemma_2_1 → Design.Lemma_2_2 → Lemma_2_4_i → Lemma_2_4_iii → Section4Construction` | `Section4Proof` | ✅（相对于四条工具引理） |
| §4 的结构：概率部分的结论 ⟹ Lemma 3.1 | 陈述 `Section4.Section4Construction`；`Section4.lemma_3_1_of_construction` | `Section4` | ✅ |
| §4 的设计（"We now describe the design"） | `Section4.T4`、`U4`、`cl4`、`place`、`placement_eq_place`、`pE`、`xE`、`mem_pEdges_place`、`host4` | `Section4Design` | ✅ |
| §4 条件 (ii) 所依据的事实、边向量 | `Section4.edgeVec_place`、`edgeVec_host4` | `Section4Span` | ✅ |
| §4 "the edge vectors of the two placements therefore differ by the swap `Q(A,x,y,A')`" | `Section4.swap_mem_of_list` | `Section4Span` | ✅ |
| §4 "Conversely, every swap of overlap `r₀` arises in this way" | `Section4.swap_mem_lattice`（`exists_list_blocks`） | `Section4Span` | ✅ |
| §4 "Every vertex lies in equally many members of `E₁` and of `E₂`" | `Section4.degree_remaining`、`IsPartialCopy.degree_singleton` | `Section4` | ✅ |
| §4 "Hence, the host satisfies the integer span condition" | `Section4.integerSpan_host4` | `Section4Span` | ✅ |
| §4 最后一段（"the placements with a given row `r` are copies of `C_b` on pairwise disjoint subsets of `I(r)` whose union is `I(r)` … a decomposition of `H`"） | `Section4.cyclesOf` 及 `cyclesOf_spec` 等、`isCopy_union_cycles`、`hasFactorDecomposition_of_design` | `Section4Assembly` | ✅ |
| **Lemma 3.2** | 陈述 `Lemma_3_2`；`lemma_3_2`（sorry） | `Statements` / `Open` | 🟡 |
| §3 Theorem 1.2 的证明 | `theorem_1_2_of_lemmas`（含 `card_filter_ge_of_sum_ge`、`mul_numCyclesGE_le`、`maxCodegree_kCompl_le`） | `Section3` | ✅ |
| §5 Stage 1 "there is a set of at least `ηM` rows … Pass to a further subsequence … at least `ηM/2` *retained* rows, and `a_i - s_i = o(n)`"；"In each retained row `i` we set aside `s_i` cycles of length `k+1` … either `s_i = 0` … or `s_i ≥ δn` … their number `ν_i` is `o(n)` … `h_i = n - (k+1)s_i ≥ ηn`"（式 (5.1)） | `exists_retained`（ε–n₀ 形式，见第 3.12 节）；`shortCycles`、`aOf`、`numRemaining`（`ν_i`）、`vertsRemaining`（`h_i`）、`vertsRemaining_add`（式 (5.1)）、`vertsRemaining_shortCycles`、`numRemaining_shortCycles` | `Section5Setup` / `Section5Row` | ✅ |
| §5 Stage 1 "let `m` be the largest power of two with `m ≤ n/(2J)`, so that `m > n/(4J)`" | `exists_m` | `Section5Setup` | ✅ |
| §5 Stage 1 "We partition `V` into `J` *anchor classes* of size `m`, each of which is identified with `Z_m`, and a set `U` of at least `n/2` vertices" | 单射 `α : Fin J × ZMod m ↪ V`；`exists_anchors`、`card_compl_anchors` | `Section5Setup` | ✅ |
| §5 Stage 1 pool、interior `I_g`、"which has `s = n-(k-1)m` vertices"、"`G = (J)_{k-1}`" | `Pool`、`card_pool`、`interior`、`mem_interior`、`card_interior` | `Section5Grid` | ✅ |
| §5 Stage 1 "A given vertex lies in the interiors of all but a proportion of at most `(k-1)/J` of the pools, so every set of at most `2k` vertices is contained in the interiors of all but a proportion `O_k(1/J)` of the pools" | `card_pools_through`、`card_pools_not_interior` | `Section5Grid` | ✅ |
| §5 Stage 1 式 (5.2)；"`𝓑_1` is the set of the odd elements of `Z_m`, each of `𝓑_2, …, 𝓑_{k-2}` is the set of the even elements" | `BCoord`、`Row`、`RRow`、`bval`、`bval_injective`、`exists_bval_iff`、`card_rrow` | `Section5Grid` | ✅ |
| §5 Stage 1 "`C` is the largest integer such that the total number `B = G(m/2)^{k-2}C` of pairs `(g,r)` is at most half the number of retained rows. Thus, `B ≤ M/2`" | `Cof`、`two_mul_card_rrow_le`、`le_Cof` | `Section5Setup` | ✅ |
| §5 Stage 1 "By (3.1), we have `C = Θ(n)` and `B = Ω(M₀)`" | `Cof_bounds`（假设：retained rows 的个数 `R₁` 满足 `c₀ n^{k-1} ≤ R₁ ≤ n^{k-1}`；这由 (3.1) 给出，尚待总装时代入） | `Section5Setup` | ✅ |
| §5 Stage 1 "We choose `B` retained rows and assign them bijectively to the pairs `(g,r)`" | `exists_reserved` | `Section5Setup` | ✅ |
| §5 Stage 1 blocks："we join the vertex of `A_a` with label `x` to the vertex of `A_{a+1}` with label `x+b_a`. This yields `m` vertex-disjoint sequences of `k-1` vertices …" | `blockAnchor`、`blockAnchor_succ`、`blockAnchor_first`、`blockAnchor_last`、`blockAnchor_injective`、`exists_blockAnchor_iff`；`pre`、`bsum` | `Section5Grid` | ✅ |
| §5 Stage 1 gaps；"The sum `b_1+⋯+b_{k-2}` is odd …, and `m` is a power of two, so this sum generates `Z_m`. Hence, the blocks and the gaps alternate along a single cyclic order which contains all `m` blocks" | `isUnit_bsum`；`unitBlock`、`unitBlock_succ`、`unitBlock_add_card`、`unitIdx`、`unitBlock_injOn`、`existsUnique_unitBlock` | `Section5Grid` | ✅ |
| §5 Stage 1 boundary windows 的类型 `L_j`、`R_j`；式 (5.3)；"the last `j` anchors before the gap lie in `A_{k-1}, …, A_{k-j}` and have the labels `z`, `z-b_{k-2}`, … the first `j` anchors after the gap lie in `A_1, …, A_j` and have the labels `z`, `z+b_1`, …" | `BType`、`BType.j`、`anchorPos`、`coordPos`、`slotLabel`、`anchorBlock`、`blockAnchor_anchorBlock`、`slotAnchors`、`card_slotAnchors`、`slotAnchors_congr` | `Section5Grid` | ✅ |
| §5 Stage 1 "Conversely, the anchors determine the coordinates in (5.3) … Thus, for a fixed pool and a fixed type, (5.3) is a bijection" | `slotAnchors_injective` | `Section5Grid` | ✅ |
| §5 Stage 1 slots："A slot with `j` anchors occurs in exactly `C(m/2)^{k-1-j}` reserved rows, once in each of them" | `card_slotRows`、`card_slotCoords` | `Section5Grid` | ✅ |
| §5 Stage 1 "a window which contains a letter of the word contains anchors of at most one block and no letter of another word. Such a window is *internal* … Otherwise, it is a *boundary window*" | 对行的骨架证明：`UnitData.uwin_left`、`uwin_internal`、`uwin_right` | `Section5Frame` | ✅ |
| §5 Stage 2 "every word has `2k` or `5J` letters … a unit initially has `ℓ₁ = 3k-1` or `ℓ₂ = 5J+k-1` vertices" | `tOf`、`unitLen` | `Section5Row` | ✅ |
| §5 Stage 2 式 (5.4)："the largest integer such that `n_i = mℓ₁ + d_i(ℓ₂-ℓ₁)` satisfies `n_i ≤ h_i - ℓ₂ν_i`"；`n_i` 是 units 的顶点总数 | `dOf`、`dOf_spec`、`le_dOf`；`unitsLen_unitLen` | `Section5Setup` / `Section5Row` | ✅ |
| §5 Stage 2 "`2Jη - o(1) ≤ (h_i-ℓ₂ν_i)/m ≤ 4J` … Hence, `d_i` is well defined, and there is a fixed `γ > 0` such that `γm ≤ d_i ≤ (1-γ)m`"（式 (5.5)）；式 (5.6) | `dOf_bounds`（`γ = η/20`，`J ≥ 6k/η`，`n ≥ 80J/η`）；`dOf_spec` | `Section5Setup` | ✅ |
| §5 Stage 2 "We choose a set of `d_i` gaps of row `i` and one block of row `i` uniformly at random, independently of each other and of the choices in the other rows" | `qRow`、`qRows`（乘积空间 `FinProb.μ`）、`qRow_support`、`qRow_marginal` | `Section5Choices` | ✅ |
| §5 Stage 2 "Beginning with the chosen block, we go through the units in their cyclic order and distribute them among the remaining cycles in a fixed order. Each cycle in turn receives the longest initial segment … This segment may be empty" | `Distr`、`fitCount`、`Distr.start`、`UnitData`、`UnitData.D`、`rowUnits` | `Section5Units` / `Section5Frame` / `Section5Row` | ✅ |
| §5 Stage 2 "All `m` units are distributed in this way. Indeed, if any unit were left over, …" | `Distr.start_N`；`rowUnits_valid` | `Section5Units` / `Section5Row` | ✅ |
| §5 Stage 2 "The gap of its last unit is called *marked*. We redirect this gap so that it ends at the first block of the sequence, and we add to its word as many letters as the cycle has vertices outside its units" | `Distr.IsLast`、`Distr.next`、`Distr.ulen`、`rowMarked` | `Section5Units` / `Section5Row` | ✅ |
| §5 Stage 2 "The blocks and words of the sequence then form a tight cycle of the required length" | `UnitData.upos`、`upos_ulen_add`、`upos_inj`、`cycEdges_eq`、`edges_eq`、`exists_role` | `Section5Frame` | ✅ |
| §5 Stage 2 "Hence, the marked gaps of a row end at the same blocks as before, possibly in a different order" | `Distr.next_bijOn` | `Section5Units` | ✅ |
| §5 Stage 2 "The words in the marked gaps and the remaining cycles without units are the *exceptional pieces* … they have at most `5Jν_i + h_i - n_i = o(n)` vertices in total" | `UnitData.excVerts`、`card_excVerts_add_le`、`card_excVerts_rowUnits_le` | `Section5Frame` / `Section5Stage2` | ✅ |
| §5 Stage 2 cell、line of cells | `CellC`、`Dir`、`dirSize`、`cellAt`、`cellRow`、`cellAt_injective`、`cellRow_cellAt_injective` | `Section5Grid` | ✅ |
| §5 Stage 2 (M1)："a line along which `z` varies lies in a single row …. On every other line, the cells lie in distinct rows, whose choices are independent. In each row, every gap is marked with the same probability. Indeed, a rotation … this probability is at most `ν_i/m`, and (M1) follows from Lemma 2.4(i), since there are polynomially many lines" | `rowMarked_translate`、`card_rowMarked_le`、`qRow_marked_le`、`M1_event`、`exists_choices` | `Section5Row` / `Section5Choices` | ✅（相对于 Lemma 2.4(i)） |
| §5 Stage 2 (M2)："we apply Lemma 2.4(iii) to the chosen sets of gaps, which is possible by (5.5). Each value of the varying coordinate gives a test … Distinct values give disjoint sets of cells. Hence, `Ω(n)` tests are passed, and, by (M1), only `o(n)` of them involve a marked gap" | `M2_event`、`exists_choices` | `Section5Choices` | ✅（相对于 Lemma 2.4(iii)） |
| §5 Stage 2 "We fix choices for which (M1) and (M2) hold" | `exists_choices`；汇总：`stage2` | `Section5Choices` / `Section5Stage2` | ✅（相对于 Lemma 2.4(i)(iii)） |
| §5 Stage 2 式 (5.7)：`m_σ = C(m/2)^{k-1-j} - o(n^{k-j})` | `mslot`、`mslot_le`、`le_mslot` | `Section5Choices` | ✅ |
| §5 Stage 2 "a *line of rows*" 的定义 | —（只在后面的阶段使用，届时再定义） | — | ❌ |
| §5 Stage 3 "Its classes are the `J` anchor classes and `U` … and `k` further classes … All classes have size `Θ(n)`, and the `k` further classes are the same for all pools" | `Cls5`、`U5`、`cl5`、`physCls`；`card_physCls_some`（`m`）、`card_physCls_none`（`n - Jm`）、`card_cl5_phys`、`card_cl5_dir`（`m/2`、`C`、`m`） | `Section5Design` | ✅ |
| §5 Stage 3 "The colours are a main colour `P` and, for each pool, auxiliary colours `S_{2k}`, `S_{5J}` and `X` and main colours `L_j` and `R_j`" | `Col5`、`Col5.aux` | `Section5Design` | ✅ |
| §5 Stage 3 word template："For each pool `g`, each `t ∈ {2k, 5J}` and each sequence of `t` physical classes contained in `I_g` … Its positions are `z`, the positions `b_1, …, b_{k-2}, c`, which form the set `r`, and `v_1, …, v_t`"；simplex template | `Tmpl5`（`TKind.word long` / `TKind.simplex`、`IntCls`）、`Pos5`、`T5` | `Section5Design` | ✅ |
| §5 Stage 3 **Table 1**（及 simplex template 的着色 `k`-集） | `HasCol`（`posSet`、`IsPWindow`、`letterIdx`）；每个着色集恰有 `k` 个位置：`HasCol.card`；"every `k`-set of positions has at most one colour"：`HasCol.unique`；`col5`、`col5_eq_some` | `Section5Design` | ✅ |
| §5 Stage 3 "A placement of a word template thus describes a word `v_1⋯v_t` in the gap `z` of the row `(g,r)`, and every such word is described by a placement of exactly one word template, since its letters determine the sequence of classes"；"A placement of a simplex template thus describes a cycle of length `k+1` of the row `(g,r)`" | `mkPl`、`placement_eq_mkPl`；`tmplOf`、`plOf`、`seq_eq_of_cls`、`mem_interior_of_cls` | `Section5Design` | ✅ |
| §5 Stage 3 placement 的边（Table 1 的像） | `sE`、`xE`、`pE`、`bE`、`slotCoords`；`mem_pEdges_mkPl` | `Section5Design` | ✅ |
| §5 Stage 3 "The edges of colours `P`, `L_j` and `R_j` of the placement describe the `t+k-1` windows which contain a letter of the word, where a boundary window with `j` anchors is represented by `j` coordinates and `k-j` letters" | `dec5`、`dec5_pE`、`dec5_bE`（decode = letters ∪ slot 的 anchors，`anchorVerts`）；`dec5_spec`（decode 到 `V` 的 `k`-子集） | `Section5Design` | ✅ |
| §5 Stage 3 "The edges of auxiliary colours of the host are as follows. For every reserved row `i=(g,r)`, there is an edge of colour `S_{t_i(z)}` on `{z}∪r` for every gap `z` which is not marked, and an edge of colour `X` on `{v}∪r` for every `v ∈ I_g`" | `haux5`、`sE_mem_haux5`、`xE_mem_haux5`；它们是 possible 的辅助色边：`haux5_possible`（`possible_sE`、`possible_xE`） | `Section5Conditions` / `Section5Design` | ✅ |
| §5 Stage 3 "Some of the edges of colour `X` will be deleted in Stage 7. In a decomposition of the host which remains after these deletions, the edges of colours `S_{2k}` and `S_{5J}` ensure that … and the edges of colour `X` ensure that …" | —（这是对 Stage 7 读出分解的说明，留到 Stage 7） | — | ❌ |
| §5 Stage 3 encodings："Every `k`-subset `e` of `V` has an *internal encoding* … a *boundary encoding* for every slot whose anchors belong to `e` and whose pool contains the other vertices of `e` in its interior" | `pE e`、`bE g τ x E`；main 色的 possible 边只有这两种：`possible_main`（逆方向——这些边确实都是 possible 的——尚未证明，见第 4 节） | `Section5Design` | ✅（一个方向） |
| §5 Stage 3 "By the bijection (5.3), every `k`-subset of `V` has at most one boundary encoding for each pool and each type, and so it has a bounded number of encodings" | `card_encodings_le`（`≤ 1 + G·2(k-1)`） | `Section5Design` | ✅ |
| §5 Stage 3 条件 (i)："the requirements of colours `S_{2k}` and `S_{5J}` which a clone completes belong to a single template, so they concern the same `t`, and they correspond to a bounded number of cells which vary along lines in the coordinate of the clone. Hence, they are covered by (M2). A requirement of colour `X` is always satisfied …" | `auxExtension_T5`（假设：(M2) 对至多 `2^K` 条 line 成立，`K = h(3k+5J+1)`；physical classes 足够大）；`req_image`；`M2_finset`（把 Stage 2 的 (M2) 改写成这里需要的形式） | `Section5Conditions` | ✅（相对于 (M2)） |
| §5 Stage 3 条件 (ii)："If they have the same colour, then they decode to distinct `k`-sets by the bijection (5.3) and the injectivity of the placement. Requirements with different numbers of anchors … a requirement of colour `L_j` and a requirement of colour `R_j` with `j<k-1`, whose anchors lie in different classes. Finally, a requirement of colour `L_{k-1}` contains a clone of `v_1`, and a requirement of colour `R_{k-1}` contains a clone of `v_t` …" | `decodeInjective_T5`（`req_dec`、`union_eq_union_split`、`anchorPos_eq_imp`） | `Section5Conditions` | ✅ |
| §5 Stage 4 "Consider a reserved row `i=(g,r)`. By Stages 1 and 2, its anchors occupy `(k-1)m` of the `n` vertices of `F_i`, and the other `s` vertices of `F_i` are the letters of the words, the vertices of the remaining cycles without units and the vertices of the `s_i` cycles of length `k+1` set aside in Stage 1" | `ancSrc`、`card_ancSrc`；`rowAnc`、`rowAnc_inj`；`card_excVerts`、`sum_letters_add`（remaining cycles 的顶点 = anchors + 未标记 gap 的字母 + exceptional pieces） | `Section5Filling` / `Section5Trial` | ✅ |
| §5 Stage 4 "In the *uniform filling*, these `s` vertices are mapped to `I_g` by a uniformly random bijection, independently for all reserved rows" | `rowFills`（`mem_fills_row`）、`image_ancMap_row`（非 anchor 的顶点映到 `I_g`）、`card_rowFills`（`s!` 个）；`fillP … 0`；独立性：各行的 filling 取乘积分布，本节的结论都是各行期望之和，见 `sum_prod_mul_sum` 与第 3.14 节 | `Section5Trial` / `Section6Balance` | ✅ |
| §5 Stage 4 "Every reserved row is then a copy of its factor on `V`, and it has exactly `n` windows" | `winCount_eq`（windows 即 `(F_i.map φ).edges`）、`TightCycleFactor.card_edges` | `Section5Trial` / `Lemmas` | ✅ |
| §5 Stage 4 "A window is *exceptional* if it contains a vertex of an exceptional piece" | `excWins`、`card_excWins_le`、`upos_mem_excVerts_iff`、`isLast_of_bwin_exc` | `Section5Filling` | ✅ |
| §5 Stage 4 "The filling determines a placement of a word template for every gap which is not marked … and a placement of a simplex template for each of the `s_i` cycles of length `k+1` … The windows which are not exceptional are precisely the windows described by the edges of main colours of these placements. The *mass* `μ_f` of an encoding `f` is the expected number of these placements, in all reserved rows, which contain `f`" | —（未做。目前 mass 直接用它所描述的 windows 来表述：`intWin`、`slot_mass`；与 Stage 3 的 placements / encodings 之间的字典见第 4 节） | — | ❌ |
| §5 Stage 4 "we divide the first `2k⌊t/(2k)⌋` letters of every word of length `t` in an unmarked gap into *segments* of `2k` consecutive letters. The *middle letters* of a segment are its `k`th letter and its `(k+1)`st letter" | `segs`、`sgL`、`mem_segs`、`card_segs`、`segSys`（`SegSys`）；middle letters：`sgL σ (k-1)`、`sgL σ k` | `Section5Filling` / `Section6Bias` | ✅ |
| §5 Stage 4 "To obtain a *biased filling*, we first choose a uniform filling. Given this filling, we resample the order of the two middle letters independently in each segment, with probabilities depending only on the two possible sequences of letters in that segment" | `biasW`、`fillP`（filling `φ` 的概率 `∏_σ(1+ε(φ∘σ))/s!`，`ε_{τT} = -ε_T`；见第 3.14 节）；`sum_fillP`（概率和为 1）、`fillP_nonneg` | `Section6Bias` / `Section5Trial` / `Section6Balance` | ✅ |
| §5 Stage 4 "All positions outside the middle pairs retain their joint distribution. In particular, the exceptional windows and the boundary windows are unchanged, since none contains a middle letter" | `sum_bias_sdiff`、`sum_bias_inv`；`bwin_inv`、`excWin_inv`；`bdWin_bias_eq`、`excWin_bias_eq` | `Section6Bias` / `Section5Filling` / `Section6Law` / `Section6Exc` | ✅ |
| **Lemma 5.1** | `Section6.lemma_5_1`（陈述的写法见第 3.14 节） | `Section6Mass` | ✅ |
| §5 Stage 4 式 (5.8) "The boundary window at `σ` of each of the `m_σ` words concerned contains `k-j` letters, which form a uniformly random `(k-j)`-subset of `I_g`, and so `μ_f = m_σ C(s,k-j)^{-1}`" | `prob_bwLet`（对 biased filling 也成立）、`slot_mass`；`slotUnit`（"there is exactly one window of the type specified by `σ` with these anchors"） | `Section6Mass` | ✅（mass 用 windows 表述） |
| §5 Stage 4 "In particular, the encodings at `σ` have total mass `m_σ`. Moreover, for every `k`-subset `e` of `V`, the masses of the encodings of `e` sum to the expected number of windows equal to `e` which are not exceptional, and this is `B/M_0 - o(1)`" | 第二句的不等式方向：`expWin_le_add`（每个 window 或含 anchor、或 exceptional、或属于 `intWin`）与 `lemma_5_1` (i)；对全部 encodings 求和的等式未单独写出（依赖上面未做的字典） | `Section6Mass` | 部分 |
| §6 式 (6.1) "let `μ_0(e)` be the expected number of these windows equal to `e` in the uniform filling, divided by `Bn`, and let `D(e) = C(n,k)^{-1} - μ_0(e)`" | `expWin`、`mu0`、`Dfun` | `Section6Balance` | ✅ |
| §6 式 (6.2) 第一部分 "every vertex lies in exactly `k` windows of every reserved row, so the numbers `μ_0(e')` in this sum add up to `k/n`. The same holds for the numbers `C(n,k)^{-1}`" | `sum_winCount`、`sum_Dfun_eq_zero` | `Section6Balance` | ✅ |
| §6 "A row with pool `g` has `2(k-1)m` windows with anchors, since every gap has `k-1` boundary windows at each of its two ends, and each of its other `n-2(k-1)m` windows is a uniformly random `k`-subset of `I_g`" | `bwin`、`bwin_eq`、`card_bdEdges`、`disjoint_ancSrc_of_notMem_bdEdges`；`card_free_window`、`row_unif_windows`、`expWin_zero_eq` | `Section5Filling` / `Section6Bias` / `Section5Trial` / `Section6Balance` | ✅ |
| §6 "All pools have the same number of rows, and all but a proportion `O_k(1/J)` of the pools contain `e` in their interiors. Hence, the windows without anchors contribute `(1-O_k(1/J))(1-2(k-1)m/n)C(s,k)^{-1}` to `μ_0(e)`. This differs from `C(n,k)^{-1}` by `O_k(1/(Jn^k))`" | `card_rows_interior`、`card_pools_not_interior`（第五轮）、`main_term_le`（常数 `k!·4^k·2k²`） | `Section6Balance` / `Section6Numeric` | ✅ |
| §6 "Consider one of the `2(k-1)` types, with `j` anchors … each of these classes contains exactly one vertex of `e`, which has probability `O_k(J^{-j})`. Given the pool, the anchors of the window correspond under (5.3) to a tuple of coordinates which is uniformly distributed over `m(m/2)^{j-1}` tuples" | `bwTgt_row`、`card_slot_triples_le`（`≤ k^j J^{k-1-j} (m/2)^{k-1-j}` 个 (pool, 坐标, gap)）、`sum_bdCnt_le` | `Section5Trial` / `Section6Balance` | ✅ |
| §6 "Here, the redirection of the marked gaps plays no role, since the marked gaps of a row end at the same blocks as before, in a different order" | `zOf`、`zOf_inj`（依赖 `Distr.next_injOn`） | `Section5Trial` | ✅ |
| §6 "Finally, the `k-j` letters of the window form a uniformly random subset of `I_g`, so they are the other vertices of `e` with probability at most `C(s,k-j)^{-1}`. Hence, the windows of this type contribute at most … `O_k(1/(Jn^k))`" | `card_window_le`、`row_bd_le`、`bdCnt_le`、`bd_term_le`、`bdWin_zero_le`（常数 `Kbd k = k^k k! 64^k`）；式 (6.2) 第二部分：`abs_Dfun_le`（`|D(e)| ≤ Kbal k/(J n^k)`） | `Section6Bias` / `Section5Trial` / `Section6Numeric` / `Section6Balance` | ✅ |
| §6 式 (6.3) "We apply Lemma 2.3 with `r=0` …, and we allow real coefficients. We multiply (2.5) by `D(e)` and add … the coefficient of `d_v` is `0` by (6.2), and the coefficient of `c` is the sum of all the numbers `D(e)`, which is `0`" | `exists_zeta` 证明中的 `key`（`G := ℝ`，`χ` 任意实函数，等价于形式线性组合的恒等式）；`hD0`、`hmid` | `Section6Swaps` | ✅ |
| §6 "For a sequence `T=(x_1,…,x_{2k})` … let `C(T) = χ({x_1,…,x_k}) + χ({x_{k+1},…,x_{2k}})`, and let `τT` be the sequence which is obtained from `T` by exchanging `x_k` and `x_{k+1}`" | `firstHalf`、`lastHalf`、`halfInd`、`tau`（`tauIdx`） | `Section6Bias` | ✅ |
| §6 "let `T` be the sequence which consists of the elements of `A` in the linear order of `V`, then `a` and `b`, and then the elements of `A'` in the linear order. By (2.3), we have `Q(A,a,b,A') = C(T) - C(τT)`" | `sortBy`、`rep`、`rep_injective`、`swap_eq_halves` | `Section6Swaps` | ✅ |
| §6 式 (6.4) | `zetaOrd`、`sum_zetaOrd_mul`、`zetaOrd_tau`；`|ζ'(T)| ≤ a(T) max|D|`（`exists_zeta` 证明中的 `h1`） | `Section6Swaps` | ✅ |
| §6 "By Lemma 2.3(ii), the list has at most `8k C(n,k)` terms. By Lemma 2.3(iii), a permutation of `V` which is applied to the linear order permutes the sequences of the terms accordingly. Hence, for a uniformly random linear order, the expectation of `a(T)` … is at most `8k C(n,k)/(n)_{2k}`" | `sortBy_map`、`rep_map`；`card_perm_comp_le`；`exists_zeta` 证明中的 `h2`（用 `Exchange.lemma_2_3_i_ii_iii` 的 (ii)、(iii)） | `Section6Swaps` | ✅ |
| §6 式 (6.5) | `exists_zeta`：`ζ(τT) = -ζ(T)`、`|ζ(T)| ≤ max|D|·8k·C(n,k)·(n-2k)!/n!`、`∑_e D(e)χ(e) = ∑_T ζ(T)C(T)`（并且 `ζ(T) = 0` 除非 `T` 的各项互不相同） | `Section6Swaps` | ✅ |
| §6 式 (6.6) "let `N(T)` be the number of segments in the reserved rows whose pools contain the elements of `T` in their interiors, so that `N(τT) = N(T)`. We have `N(T) ≥ ηBn/(16k)`" 及其证明 | `segCount`、`NT`、`NT_tau`；`vertsRemaining_le_segCount`、`sum_letters_le_card_segs`（`⌊t/(2k)⌋ ≥ t/(4k)`）、`NT_ge` | `Section6Law` / `Section5Filling` | ✅ |
| §6 "In the uniform filling, the letters of a segment of a row with pool `g` form every sequence of `2k` distinct vertices of `I_g` with probability `1/(s)_{2k}`. Moreover, given the vertices which are not middle letters and the set of the two middle letters of every segment, the orders of the middle letters of the segments are independent, and each of the two orders has probability `1/2`" | `sum_fills_segSeq`；`sum_bias_erase`（对换一个 segment 的两个 middle letters 是 fillings 上保持其余一切的对合） | `Section6Bias` | ✅ |
| §6 式 (6.7) "`ε_T = Bn(s)_{2k} ζ(T)/N(T)`. This is consistent, since `ε_{τT} = -ε_T` … `|ε_T| = O_k(1/(ηJ))`, so `|ε_T| ≤ 1/2` when `J` is large. In the biased filling, the letters of the segment thus form the sequence `T` with probability `(1+ε_T)/(s)_{2k}`" | `epsT`、`epsT_tau`、`abs_epsT_le`；`exists_biased_filling` 中的 `hε2`（假设 `256k²·Kbal k ≤ ηJ·k!`）；`sum_bias_word`（取 word 为一个 segment） | `Section6Law` / `Section6Bias` | ✅ |
| §6 (iii) 的证明 "in the uniform filling, a sequence of `t` distinct vertices of `I_g` is the word in a given gap with `t_i(z)=t` with probability `1/(s)_t`. The bias multiplies this probability by a factor between `1/2` and `3/2` for each of the at most `5J/(2k)` segments of the word" | `sum_bias_word`、`sum_bias_word_row`、`word_prob`（`2^{-5J}/n^t ≤ P ≤ 6^{5J}/n^t`） | `Section6Bias` / `Section5Filling` / `Section6Law` | ✅ |
| §6 (i) 的证明 "A window which contains exactly one of the two middle letters of a segment consists of the first `k` or of the last `k` letters of this segment. Every other window contains both middle letters or none of them … Hence, by (6.7), the bias adds to the expected number of windows equal to `e` the coefficient of `χ(e)` in `∑_T N(T) ε_T/(s)_{2k} C(T) = Bn∑_T ζ(T)C(T) = Bn∑_{e'}D(e')χ(e')` … the expected number of windows equal to `e` in the biased filling is therefore `Bn(μ_0(e)+D(e)) = B/M_0`" | `edge_inv`、`half_mem_edges`；`sum_bias_windows`；`expWin_eq`；`expWin_epsT`（`= Bn/C(n,k)`） | `Section5Filling` / `Section6Bias` / `Section6Law` | ✅ |
| §6 "The windows with anchors and the exceptional windows are not affected by the bias. By the calculation for (6.2), the windows with anchors contribute `O_k(B/(JM_0))` to this expected number, which is at most `B/(4M_0)` when `J` is large" | `bdWin_bias_eq`、`bdWin_le_quarter`（假设 `8(k-1)·Kbd k ≤ J·k!`） | `Section6Law` | ✅ |
| §6 "A row has `o(n)` exceptional windows without anchors, each of which is equal to `e` with probability at most `C(s,k)^{-1}`, so these windows contribute `o(1)`. The exceptional windows with anchors are the boundary windows at the marked gaps. Such a window can be equal to `e` only if its anchors are those of a slot whose anchors lie in `e` …, and the number of such slots is bounded … This window is exceptional if and only if the gap of `σ` is marked in that row. For types `R_j` this follows since the marked gaps of a row end at the same blocks as before. By (5.7), there are `o(n^{k-j})` such rows … Hence, these windows contribute `o(1)` as well" | `excWin`、`excWin_bias_eq`、`row_exc_le`、`zOf_mem_marked`（依赖 `Distr.isLast_pred_of_first`、`isLast_pred_M`）、`excWin_le`（`≤ Kexc k J·(E₁+Λ)/n`；这里直接用 (M1) 对 `c` 方向的 line 的界 `Λ`，而不经过 `m_σ`） | `Section6Exc` / `Section5Trial` | ✅ |
| §6 (ii) 的证明 "consider first an encoding `f` at a slot `σ` with `j` anchors. The boundary windows are distributed as in the uniform filling, so `μ_f = m_σ C(s,k-j)^{-1}`, which is `Ω(1)` by (5.7). Consider now the internal encoding of a `k`-subset `e` of `V`. It describes the windows equal to `e` which have no anchors and are not exceptional. By (i), its mass is at least `3B/(4M_0) - o(1)`, which is `Ω(1)`, since `B = Ω(M_0)`" | `slot_mass`、`slot_mass_ge`（`≥ (c_C/2)(8J)^{-k}`，用 `le_mslot`，即式 (5.7)）；`intWin`、`expWin_le_add`、`intWin_ge`（`≥ 3Bn/(4C(n,k)) - Kexc(E₁+Λ)/n`；"`B = Ω(M_0)`" 留给使用者代入） | `Section6Mass` | ✅（mass 用 windows 表述） |
| §5 Stage 5–7（嵌入 exceptional pieces、integer span 条件、随机 host 与读出分解） | — | — | ❌ |
| §7 Theorem 1.1 的证明 | `theorem_1_1_of_theorem_1_2` | `Section7a` | ✅ |
| §7 Corollary 1.3 的证明 | `corollary_1_3_i_aux`、`corollary_1_3_of_theorem_1_2` | `Section7b` | ✅ |
| §8 Prop 1.4：`n = t(1+q·k!)` 可容许 | `admissible_of_factorial_dvd`、`admissible_prop_1_4` | `Section8a` | ✅ |
| §8 Prop 1.4：最后一段（无分解包含全部这些因子） | `no_decomposition_of_blocked_edge` | `Section8a` | ✅ |
| §8 Prop 1.5：度数、`δ_2(H)`、式 (8.2)–(8.4)、无紧圈分解 | `Prop15.isRegular_graph`、`Prop15.minCodegree_graph`、`Prop15.sum_wt_graph`、`Prop15.wt_triple`、`Prop15.sum_wt_tightCycle`、`Prop15.not_hasTightCycleDecomposition`、`proposition_1_5` | `Section8b` | ✅ |
| Theorem 9.1 (Ehard–Joos) | 陈述 `EhardJoos_Theorem` | `Section9` | 📄 |
| Theorem 9.2 (Keevash) | 陈述 `Keevash_Theorem` | `Section9` | 📄 |
| Lemma 9.3 (Design criterion) | 陈述 `Design.Lemma_9_3`（条件 (ii)(iii) = `Extension`、`Weights`） | `Design` | 📄 |
| §9：Lemma 2.1、Lemma 9.3、Lemma 2.2 的证明 | — | — | ❌ |
| 引用结果 [RRS] | 陈述 `RRS_Theorem`（作为 `corollary_1_3` 的显式假设） | `Statements` | 假设 |

---

## 3. 形式化约定（陈述与论文的对应方式）

以下是把论文的自然语言陈述变成 Lean 陈述时采用的约定，请在审阅 `Statements.lean` 时对照。

### 3.1 k-图与顶点集
- 按 §2 "We identify a k-graph H with its set of edges"，`n` 个顶点上的 k-图是有限类型 `V`
  （`n = Fintype.card V`）上的 `Finset (Finset V)`。
- "对所有充分大的 n" 写成 `∃ n₀, ∀ V, n₀ ≤ Fintype.card V → …`。

### 3.2 紧圈因子
- 紧圈的循环序用 `c : ZMod t → V`（单射，下标模 `t`）表示，边是 window
  `{c x, c (x+1), …, c (x+k-1)}`。
- 因子 `TightCycleFactor k V` 是论文定义 "a union of vertex-disjoint tight cycles covering all
  vertices" 的字面翻译：共 `numCycles` 个圈，第 `i` 个圈长 `len i ≥ k+1`，循环序为
  `cyc i : ZMod (len i) → V`，字段 `bijective` 表示各圈点不交且覆盖全部顶点。
- `h(F) = ∑_{i : len i ≥ k+2} len i`。
- 因子列表 `F_1,…,F_M` 写成 `F : ι → TightCycleFactor k V`（`M = Fintype.card ι`）。由于
  copy 只依赖同构类，把所有因子都放在宿主图的顶点集 `V` 上不失一般性。

### 3.3 渐近叙述的 ε–n₀ 化（Lemma 3.1、3.2）
论文 §3 的 "setting" 是一列 `kM`-正则 k-图，`n → ∞` 且 `Δ_{k-1}(\overline H) = o(n)`，结论对充分大
的 `n` 成立。按 §2 关于渐近记号的约定展开，得到等价的量词形式：

- `Δ_{k-1}(\overline H) = o(n)` ⟶ `∃ ε > 0, …, Δ_{k-1}(\overline H) ≤ ε n`；
- Lemma 3.2 中 "`F_i` has `o(n)` cycles of length at least `k+2`"（对这些行一致）⟶
  "至多 `ε n` 个这样的圈"。

（等价性：若量词形式不成立，对 `ε = 1/j`、`n₀ = j` 取反例即得到一列违反论文陈述的例子；反向显然。）
相应地，§3 中"取一列反例"的紧致性论证在 `Section3.lean` 中被改写成直接的量词证明，两种情形与论文
完全相同：某个固定长度 `b ∈ [k+2, D]` 承载至少 `γ n M` 个点 ⟶ Lemma 3.1；否则长圈总数很小 ⟶
Markov 不等式 + Lemma 3.2。

### 3.4 Lemma 2.3 (Exchange)
- 论文中 `𝓔` 是 possible edges 上的自由阿贝尔群，`χ(e)` 是基向量，`𝓛` 是 placements 生成的子群。
  引理只用到 "`χ(e)` 是某个阿贝尔群的元素"，因此形式化中 `χ : Finset V → G` 是到**任意**阿贝尔群
  `G` 的**任意**映射（取 `G = 𝓔` 即论文情形），`𝓛` 是任意子群 `L`。序列 `𝒮_e` 在自由阿贝尔群中
  构造，不依赖于 `G` 与 `χ`。
- (iii) 中 "线性序" 用双射 `σ : V ≃ Fin n` 表示；"把置换 `π` 作用到线性序上" 即 `σ ∘ π⁻¹`。
- (iv) 中的 "finite families" 用带指标的族 `E : ι → Finset V` 表示（允许重复）。

### 3.5 引言中的例子
- 顶点集取任意满足 `x + x = 0` 的有限阿贝尔群 `V`（`𝔽_2^d = Fin d → ZMod 2` 是特例）；在 `𝔽_2`
  上，二维子空间恰是 4 元子群，故 `U` 取遍 `{U : AddSubgroup V // Nat.card U = 4}`。
- 后半（`example_no_decomposition`）证明得比论文略一般：`n` 为偶数时，若列表中恰有一个因子含一个长为
  8 的圈、其余所有圈长都是 4，则 `K_n^{(3)}` 不能分解成该列表。`ExampleFU.example_F2d_no_decomposition`
  是论文的原始情形（把 `F_{U₀}` 换成一个含 8-圈的因子 `F'`）。

### 3.6 Corollary 1.3 的证明
论文中只在 `b > 0` 时才取 Hamilton 紧圈；形式化中统一地取（`b = 0` 时删去 0 个 wreath，`H' = H`），
逻辑上相同。`η` 取为 `min(1/4, ε/2)`（论文取 `0 < η < min{1/4, ε/2}`，二者都满足证明所需的不等式）。

### 3.7 Proposition 1.4、1.5
- Prop 1.4 的陈述中，顶点集取 `Fin n`；"chosen" 的 `(k-1)`-子集即 `e` 的除 `S₀` 外的 `(k-1)`-子集。
- Prop 1.4 的构造（`Section8c.lean`）逐段跟随论文的证明，以下几处是形式化时的具体选择：
  - 圈 `Q_{S,x}` 的循环序中，`S ∪ {x}` 占前 `k` 个位置，`x` 放在第 2 个位置（论文只要求"既非首也非尾"）；
    用 `t ≥ 2k`（由 `k! ≥ 2k`）证明其余每个 window 在 `e` 外至少有两个点。
  - 性质 (8.1) 写成：对不同的 `i, j`，`({x_i} ∪ F_i) ∩ ({x_j} ∪ F_j)` 至多一个元素，其中 `F_i` 是
    further vertices 的集合（`{x_i} ∪ F_i` 正是圈 `i` 在 `e` 外的顶点集）。
  - 把 `V'` 划分成大小为 `t` 的块，用双射 `σ : V' ≃ R × C`（`|C| = t`，行即块）表示；"随机选 `t-1` 个
    块、期望小于 1"写成计数（一阶矩）论证。一个 forbidden 集被"新块"包含的概率，论文给出
    `O_k(n^{1-k})`、`O_k(n^{-k})`；形式化中只用其中 2 个（与 `Z` 相交时）或 3 个（否则）所需的块被选中
    来估计，即 `r(r-1)/(N(N-1))` 与 `r(r-1)(r-2)/(N(N-1)(N-2))`，这已足够（期望为 `O_k(1/n)`）。
  - "每个顶点在 `O_k(n)` 个 forbidden 集中、共 `O_k(n²)` 个"取为显式的 `2|ι|t` 与 `2|ι|n`
    （`|ι| = (k-1)(n-k)` 是圈的个数）；"`q` 充分大"取为显式的 `q₀`。
- Prop 1.5 的顶点集取 `ZMod 3 × ZMod a`，`v_{i,j} = (i, j)`。三元组的权定义为：`V_1` 中恰两点且
  `V_2` 中恰一点时为 `1`，`V_2` 中恰两点且 `V_1` 中恰一点时为 `-1`，否则为 `0`（即论文的 `f(x,y)`）。

### 3.8 Lemma 2.5 (Random greedy choice)
- 变量是 `0, …, N-1`（`Fin N`），按此顺序赋值；值取自有限类型 `α`。过程由 `S : List α → Finset α`
  给出：前面的变量依次取值 `v₀, …, v_{i-1}` 之后，第 `i` 个变量从集合 `S [v₀, …, v_{i-1}]` 中均匀
  随机取值（"which may depend on the values assigned before"）。`seqProb S x` 是得到赋值 `x` 的概率，
  事件的概率是对其中赋值求和；`sum_seqProb` 证明总和为 1。
- "至少 `n/3` 个值"写成 `n ≤ 3 * (S l).card`，对所有长度 `< N` 的列表 `l` 要求（不可能出现的历史上，
  集合 `S l` 无关紧要，可任意取）。
- 事件 `GEvent N α`：变量集 `vars`（`d(E) = vars.card`）和赋值集 `asg`（`|E| = asg.card`）。事件族用
  指标族 `E : J → GEvent N α` 表示（允许重复）。
- 论文证明给出的是定量结论（`lemma_2_5_quantitative`）；论文陈述的渐近形式（`lemma_2_5`）展开为：
  对任意 `ε > 0` 和指数 `C`，存在 `δ > 0` 和 `n₀`，使得 `n ≥ n₀` 且 (2.7) 左端 `≤ δn` 时，至少 `εn` 个
  事件发生的概率 `≤ n^{-C}`。证明中与论文一样取 `t = ⌈log² n⌉`。

### 3.9 没有证明的引理的陈述（Lemma 2.1、2.2、2.4、9.3）：设定与渐近展开
**请对照原文复核。** 其中 Lemma 2.1、2.2、2.4(i)、2.4(iii) 的陈述是 `lemma_3_1_of_tools` 的假设，
在 §4 的证明中被实际使用；Lemma 2.4(ii)、Lemma 9.3 的陈述没有被任何证明使用。
- 概率空间：任意概率空间 `(Ω, μ)`（Mathlib 的 `Measure` + `IsProbabilityMeasure`）。"以概率
  `1 - n^{-ω(1)}` 成立"展开为"对任意 `C` 存在 `n₀`，`n ≥ n₀` 时失败概率 `≤ n^{-C}`"；"with high
  probability"展开为"对任意 `γ`（或 `δ`）`> 0`，…，失败概率 `≤ γ`"。`Θ`、`Ω` 中的隐含常数在 `ε`、`n₀`
  之前全称量化；假设中的 `o(1)`、`o(n)` 换成 `≤ ε`、`≤ εn`。
- **Lemma 2.1**：每个三元组（`PackTriple`）的顶点集是任意有限类型 `W`（`N = |W|`），因子列表的指标集
  是任意有限类型 `J`（`m = |J|`）；随机子图 `G_ρ` 用其分布刻画（`IsRandomSubgraph`：
  结果为 `A ⊆ G` 的概率是 `ρ^{|A|}(1-ρ)^{|G|-|A|}`），各三元组的随机子图定义在同一概率空间上，对联合
  分布不作任何假设（"need not be independent"）。"`ξ` tends to 0 sufficiently slowly"展开为：对任意
  `γ > 0` 存在 `ξ₀ > 0`，使得每个 `ξ ∈ (0, ξ₀]` 都对充分大的 `n` 成立（此时要求
  `Δ_{k-1}(\overline G) ≤ εn`，`ε` 依赖 `ξ`），结论是 `Δ_{k-1}(L) ≤ γρn` 且失败概率 `≤ γ`。这正是 §9
  中该引理的证明所给出的结论，由它可得论文的序列形式。
- **Lemma 2.2 / 9.3**：classes、colours、templates 以及每个模板的 positions 是任意有限类型
  （`T.Cls`、`T.Col`、`T.Tmpl`、`T.Pos τ`）；coloured edge 是 `Finset U × T.Col`；向量以全部 coloured edge 为指标（不可能
  的边上坐标恒为 0）；line 由"其余 `k-1` 个点 `s₀`、变动顶点所在的 class `κ`、颜色 `c`"给出；
  随机选择用联合分布刻画（`IsRandomSelection`）；"`h` depends only on the templates"体现为 `∃ h`
  位于所有常数之前。Lemma 2.2 的条件 (i) 中"the clone completes"的 requirement 是包含该 clone 且其余
  clone 都已放置的 requirement。
- **Lemma 2.4**：(i) 中独立随机变量是 `Y i : Ω → β i`（`iIndepFun`），第 `j` 个事件由 `D j` 中至多
  `a` 个变量决定（这些变量落在可测集 `B j` 中）；(ii) 中"在 0 与 1 之间均匀分布"用分布函数刻画；
  (iii) 中独立均匀随机子集用联合分布刻画，`p ≤ n^{P₀}`。

### 3.10 §4 的设计与归约
- 模板系统 `T4 k b`：classes 是 `Option (Fin (k-1))`（`none` 是 `V`，`some i` 是第 `i` 个 row class）；
  colours 是 `Bool`（`false` = 主色 `P`，`true` = 辅助色 `X`）；唯一的模板的 positions 是
  `ZMod b ⊕ Fin (k-1)`；`P` 色集合是 `ZMod b` 上循环序的 windows，`X` 色集合是"一个 `V` 中的 position
  加上全部 `k-1` 个 row position"。
- 顶点集 `U4 V k m = V ⊕ (Fin (k-1) × Fin m)`。论文中每个 row class 是 `Z_m` 的拷贝；设计本身只用到
  它的底集，所以这里用 `Fin m`，一行 `r` 是映射 `Fin (k-1) → Fin m`（标签 `ℓ(r)` 只在概率部分出现）。
- placement 与数据 `(c, r)` 一一对应：`c : ZMod b → V` 是 `b` 个不同顶点的循环序，`r` 是一行
  （`place`、`placement_eq_place`）。
- `host4 b I Hrem`：`X` 边是 `{v} ∪ r`（`v ∈ I r`），`P` 边是 `Hrem` 的成员。归约中取
  `Hrem = H ∖ ⋃ P i`（"precisely the edges of `H` outside the packings"）。
- `IsPartialCopy k b u F I P`："`P` 是 `F'` 在 `V ∖ I` 上的拷贝"，其中 `F'` 由 `F` 去掉 `u/b` 个长为 `b`
  的保留圈得到：存在保留圈的指标集 `Res`（`|Res|·b = u`，长度都是 `b`）和把其余圈上的顶点单射到
  `V ∖ I` 的映射 `ψ`，使 `P` 是其余圈的边在 `ψ` 下的像。
- overlap `r₀ = max{0, 2k-b}` 写成自然数的截断减法 `2 * k - b`。
- integer span 验证中"任意把 `I(r)` 划分成大小为 `b` 的集合并各放一个模板"用双射
  `Fin (u/b) × ZMod b ≃ I r` 实现。
- **`Section4Construction` 与两部分的分工。** `Section4Construction`（`Section4.lean`）是论文概率部分
  所建立的结论：存在 `m > 0`、`b ∣ u`、单射 `rows : (Fin (k-1) → Fin m) → ι`、`|I r| = u`、两两边不交
  的 `P i ⊆ H`（未选中的行是 `F i` 的拷贝，选中的行是 `IsPartialCopy`），并且"`host4` 满足 integer span
  条件 ⟹ `host4` 有模板分解"。它现在是**定理**（`section4Construction_of_tools`，由四条工具引理推出）。
  确定性部分是两条无条件的定理：对任意满足结构条件的数据 `(m, u, rows, I, P)`，(1) host 满足 integer
  span 条件（`integerSpan_host4` + `degree_remaining`），(2) host 的任何模板分解都给出 `H` 的因子分解
  （`hasFactorDecomposition_of_design`）。三者合起来就是 `lemma_3_1_of_tools`。

### 3.11 §4 概率部分的形式化约定
- **概率空间。** §4 的两次随机选择都是"有限多个相互独立的选择"，用 `FinProb.lean` 的有限乘积空间
  表示：样本空间 `FunΩ ι A = ι → A`（σ-代数取全体子集），第 `i` 个坐标的分布是 `q i : PDist A`，
  测度 `μ q` 下结果 `ω` 的概率是 `∏ i, (q i).p (ω i)`。`μ_box` 给出"每个坐标各一个条件"的事件的概率，
  `iIndepFun_coord` 证明各坐标在 Mathlib 的意义下相互独立（Lemma 2.4(i) 的假设需要它）。
  - 随机集合 `I_j`：样本空间 `FunΩ (ZMod T) (Finset V)`，每个坐标在 `u`-子集上均匀分布（`qU`）。
  - 随机分配：样本空间 `FunΩ (Finset V) (Option (Option (ZMod T)))`；`ω e = none` 表示 `e` 不分配给任何
    index（即 `e ∈ R`），`some none` 表示 index `*`，`some (some j)` 表示 index `j ∈ Z_T`。对 `k`-子集
    `e`，index `*` 的概率是 `p_*`，index `j` 的概率在 `e ⊆ V_j` 时是 `p_j`、否则是 `0`（`asgP`）；
    不是 `k`-子集的集合恒取 `none`。
- **行与标签。** 每个 row class 取 `Fin m`，一行是 `r : Fin (k-1) → Fin m`，标签
  `label T r = (r_1 + ⋯ + r_{k-1} mod T) ∈ ZMod T`，`Irow I r = I (label T r)` 即 `I(r) = I_{ℓ(r)}`。
- **`η₁ = min{η, 1}`。** `Lemma_3_1` 的陈述没有假设 `η ≤ 1`，所以定义 `m`、`u` 时用 `η₁` 代替 `η`
  （`η ≤ 1` 时就是论文的参数）。`m` 取为不超过 `n` 且满足 `m^{k-1} ≤ η₁M/2` 的 `T` 的最大倍数
  （`exists_m`，用 `Nat.findGreatest`；由 `η₁M/2 < n^{k-1}`，限制 `m ≤ n` 不改变这个最大倍数。此后的论证
  只用到 `T ∣ m`、`m^{k-1} ≤ η₁M/2` 与 `c₁n/2 ≤ m ≤ n`），`u = b⌊η₁n/(2b)⌋`。
- **(R1)–(R3)。** (R1) 的误差 `o(T)` 取 Lemma 2.4(i) 给出的显式界 `T^{7/8}`；`a'_e` 是满足
  `e ∩ I_j = ∅`（即 `e ⊆ V_j`）的 `j` 的个数。(R2)、(R3) 中的 "any bounded number" 是"至多 `a` 个"，
  其中 `a = max(h^{k-1}, b·h·h^{k-1})` 是条件 (i) 中实际出现的标签数 / 数对个数的上界（`h` 是 Lemma 2.2
  给出的常数）；`c` 是 `Ω(n)`、`Ω(T)` 中的隐含常数。
- **placement 的计数。** 论文直接给出个数 `b(u-1)_{b-1}` 与 `b·k!·(u-k)_{b-k}`。形式化证明的是等价的
  `u·#{c : v ∈ c} = b·(u)_b` 与 `\binom uk·#{c : e 是 c 的 window} = b·(u)_b`（`c` 取遍 `I(r)` 中 `b`
  个不同顶点的循环序；双计数 + 对称性），由此得到权和为 `1` 与 `w_u`。
- **`F'_r`。** `exists_subfactor` 在任意一个 `n - u` 元顶点集 `W` 上构造"由 `F` 的其余圈组成的因子"，
  并给出把其余圈上的顶点单射到 `W` 的映射；这里 `W = {v // v ∉ I j}`，`H` 在 `V_j` 上的诱导子图是
  这个子类型上的 k-图 `GL H I j`。
- **渐近记号的常数。** `c₁`（`m ≥ c₁n/2`）、`Wmin`（`W(e) = Ω(1)`）、`K₁`（`B w_u, B w_{n-u} = O(1)`）、
  `ϑ`（(R1) 的 `o(T) ≤ ϑT`）、`ξ`（Lemma 2.1 的参数，取为常数）、`γ`（Lemma 2.1 的结论 `o(ρn) ≤ γρn`）、
  `ε₂`（Lemma 2.2 的 `o(1)`、`o(n)`）；它们的取法与先后顺序见 `Section4Proof.lean` 的开头。
  调用 Lemma 2.1 时：`T + 1` 个三元组，`Ctr = 3`，`c₀ = 1/2`，`C₀ = 1`，`cρ = min(β₀/2, 1/4)`。
  调用 Lemma 2.2 时：`c₀ = c₁/2`，`C₀ = 1`，`Cenc = 1`，`cπ = Wmin`，`c₃ = c·c₁/4`（`c` 来自
  (R2)(R3)），`c₄ = 1/b`，`C₄ = 2^b(4/η₁)^{b-1}`，`δ = 1/4`。
- **"We fix an outcome"。** 失败概率至多 `0 + γ + 1/4 < 1`：除论文的两个事件（packing 不存在；Lemma 2.2
  的结论不成立）外，还排除了概率为 `0` 的事件"某个 `k`-子集被分配给了 `e ⊄ V_j` 的 index `j`"
  （`FinProb.μ_support`；在论文里这是随机分配定义的一部分）。
- **扰动。** 每条 line 上的改动数至多为 `Δ_{k-1}(L) + Δ_{k-1}(\overline H)`，其中
  `Δ_{k-1}(L) ≤ γp_*n + T·γp_jn`；合计 `≤ ε₂n`（`construction_of_outcome` 的假设 `hβ`，由 `rho_bounds`
  给出）。

### 3.12 §5 Stage 1、Stage 2 的形式化约定

- **顶点集。** 论文先在"一个抽象的 `n` 点集（仍记作 `V`）"上描述构造，到 Stage 5 才选定它与 `V(H)` 之间的
  双射。形式化中直接在 `V` 上工作：`J` 个 anchor classes 由一个单射 `α : Fin J × ZMod m ↪ V` 给出
  （`α (A, x)` 是 anchor class `A` 中 label 为 `x` 的顶点），`U` 是它的像的补集。Stage 1、2 的结论对
  **每一个** `α` 成立（多数结论根本不涉及 `α`）；`α` 的选取留给 Stage 5。
- **参数。** `m = 2^e = 2·hm`（`hm = m/2`），`2Jm ≤ n < 4Jm`。`𝓑_a` 的元素用 `Fin hm` 编号：
  `bval m a y = 2y + [a = 0]`（`a` 从 `0` 起编号，所以 `a = 0` 对应论文的 `𝓑_1`，取奇数；其余取偶数）。
- **pools、行。** `Pool k J := Fin (k-1) ↪ Fin J`（`k-1` 个互不相同的 anchor classes 的序列）；
  `Row k hm C := (Fin (k-2) → Fin hm) × Fin C` 是式 (5.2) 的指标 `r = (b_1, …, b_{k-2}, c)`；
  reserved row 即二元组 `(g, r) : RRow k J hm C`。Stage 2 的结论对一族因子
  `F : RRow k J hm C → TightCycleFactor k V` 陈述；总装时取 `F := F ∘ ρ`，其中 `ρ` 是
  `exists_reserved` 给出的单射。`SA i` 是第 `i` 行被留出（set aside）的 `s_i` 个长为 `k+1` 的圈的集合，
  `numRemaining`、`vertsRemaining` 即 `ν_i`、`h_i`。
- **retained rows（Stage 1 第一段）的 ε–n₀ 形式。** 论文沿子列论证（"a median of the ratios `a_i/n`
  converges to a limit `λ`"，分 `λ > 0` 与 `λ = 0` 两种情形）。按第 3.3 节的约定展开后是一个关于单个因子
  列表的有限命题 `exists_retained`：给定阈值 `δ₀ ≥ 0`，在满足假设的至少 `ηM` 行中，**或者**至少一半满足
  `a_i ≥ δ₀ n`（保留它们，取 `s_i = a_i`，对应 `λ > 0`、`δ = δ₀`），**或者**至少一半满足 `a_i < δ₀ n`
  （保留它们，取 `s_i = 0`，对应 `λ = 0`，此时 `a_i - s_i < δ₀ n`）。两种情形下都有至少 `ηM/2` 个
  retained rows、`ν_i ≤ (ε + δ₀) n`、`h_i = n - (k+1)s_i ≥ ηn`，并且"either `s_i = 0` for every retained
  row or `s_i ≥ δn` for every retained row"。总装时先取第二种情形所需的容许量并令 `δ₀` 为它的一半，再取
  第一种情形的常数（可以依赖 `δ₀`）。这一步的总装属于尚未完成的部分。
- **blocks、gaps、units。** 起始 label 为 `x` 的 block 的第 `a` 个 anchor 是
  `blockAnchor g b x a = (g a, x + b_1 + ⋯ + b_a)`（`a` 从 `0` 起）。gap `z` 从结束于 label `z` 的 block
  通向起始于 label `z` 的 block。令 `β = b_1 + ⋯ + b_{k-2}`（`bsum`），从选定的 block `x₀` 出发、按循环序的
  第 `q` 个 unit 由 block `unitBlock β x₀ q = x₀ + qβ` 与它后面的 gap `x₀ + (q+1)β` 组成。
- **boundary windows、slots。** 类型 `τ : BType k = Bool × Fin (k-1)`：`τ.1 = false` 为 `L_j`，`true` 为
  `R_j`，`j = τ.2 + 1`。slot 没有单独的类型，而是用代表元 `(g, τ, z, b)` 表示，其中只有 `b` 在
  `coordPos τ` 上的分量有意义（`slotAnchors_congr`）；`slotAnchors_injective` 即式 (5.3) 的双射性。
- **units 的分配。** `Section5Units.lean` 对抽象的数据 `Distr`（units 的长度、圈的容量）定义贪心分配，
  `Distr.Valid ℓ` 是论文所用的条件（每个 unit 的长度在 `1` 与 `ℓ` 之间，且
  `n_i + ℓ·(可接收 unit 的圈数) ≤ h_i`）；`rowUnits_valid` 说明当 `n_i ≤ h_i - ℓ₂ν_i` 时它成立。
- **行的骨架。** `UnitData.upos q a` 是 `F_i` 中承担"第 `q` 个 unit 的第 `a` 个位置"这一角色的顶点（前
  `k-1` 个位置是 block 的 anchors，其余是 word 的 letters；marked gap 的 word 已按论文加长）。也就是说，
  这里记录的是 `F_i` 的每个顶点在构造中的**角色**；把这些角色映到 `V` 中具体的顶点（anchors 映到 `α`
  规定的顶点、其余顶点映入 `I_g`）是 Stage 4（filling）与 Stage 5 的内容，尚未形式化。`edges_eq` 把
  `F_i` 的边集分解为各 unit 的 windows 与没有 unit 的圈的边。
- **随机选择与 "with high probability"。** 所有 reserved rows 的选择是乘积空间
  `FunΩ (RRow k J hm C) (Finset (ZMod m) × ZMod m)` 的一个元素 `ω`（`(ω i).1` 是所选 gaps 的集合，
  `(ω i).2` 是所选 block 的起始 label），第 `i` 个坐标在"第一分量恰有 `d_i` 个元素"的二元组上均匀分布
  （`qRow`）。论文说 (M1)、(M2) "hold with high probability" 然后 "We fix choices for which (M1) and
  (M2) hold"；形式化的结论是这样的选择**存在**（`exists_choices`）：对坏事件用 Lemma 2.4(i)(iii) 给出
  `n^{-C₁}` 的上界，再对多项式多个 lines / line 族作 union bound（并排除概率为 `0` 的"选出的集合大小不是
  `d_i`"）。
- **(M1)、(M2) 的显式形式。** 设一条 line 有 `N` 个 cells（`N = hm`、`C` 或 `m`），`νmax` 是各行 `ν_i`
  的上界。(M1)：marked cells 的个数 `≤ N·νmax/m + N^{7/8}`（当 `νmax = o(n)` 时即 `o(n)`）。(M2)："a
  bounded number of lines" 是 `a₀` 条 line（由各自的一个 cell `base i` 给出，沿同一个坐标 `dir` 变化），
  结论是满足要求的坐标值的个数 `≥ c₂N - a₀(N·νmax/m + N^{7/8})`；`t = 5J` / `t = 2k` 用 `pos = true` /
  `false` 表示，"`t_i(z) = t`" 即 `ChosenAt … ↔ pos = true`。
- **marked gaps 只通过两条性质进入 (M1) 的证明**：每行至多 `νmax` 个 marked gaps（`card_rowMarked_le`），
  以及"a rotation of the cyclic order of the units, applied to the chosen block and to the chosen set of
  gaps, … rotates the marked gaps"（`rowMarked_translate`）。`exists_choices` 对满足这两条性质的任意
  `mark` 陈述，`stage2` 再代入 `rowMarked`。
- **`stage2` 的假设**：`J ≥ 6k/η`（"`J` sufficiently large"）、`h_i ≥ ηn`、`ν_i ≤ νmax`、
  `2ℓ₂·νmax ≤ ηn`（"`ν_i = o(n)`"）、`log² n ≤ C ≤ n²`（由 `C = Θ(n)` 推出）。结论中 exceptional pieces
  的顶点数上界是 `(10J + k - 1)ν_i + 5J - 2k`，即论文的 `5Jν_i + h_i - n_i` 与式 (5.6) 合起来。

### 3.13 §5 Stage 3 的形式化约定

- **模板系统只依赖固定的参数。** Lemma 2.2 的陈述中模板系统在 `n` 之前给定（"finitely many fixed
  templates"）。`T5 k J simp` 只依赖 `k`、`J` 与一个布尔量 `simp`（是否有 simplex templates，即论文的
  "If `s_i ≥ δn` in the retained rows"）；`m`、`C`、`α` 只出现在顶点集 `U5 V k hm C m` 与类映射 `cl5 α` 中。
- **类。** `Cls5 k J = Option (Fin J) ⊕ Dir k`：`Sum.inl none` 是 `U`，`Sum.inl (some A)` 是 anchor class
  `A`，`Sum.inr d` 是坐标 `d` 的类（`Dir k` 即 `b_1, …, b_{k-2}`、`c`、`z`，与 Stage 2 的 cells 的坐标是
  同一个类型）。顶点集 `U5 = V ⊕ Σ d, Fin (dirSize hm C m d)`：坐标 `d` 的类有 `m/2`、`C` 或 `m` 个元素；
  `z` 的类是 `Fin m`（"a copy of `Z_m`"），通过 `coord` / `cellOf` 与 cell 的 `z` 坐标互相转换。
- **颜色。** `Col5.P`、`Col5.S g long`（`long = false` 为 `S_{2k}`，`true` 为 `S_{5J}`）、`Col5.X g`、
  `Col5.B g τ`（`τ : BType k`，即 `L_j` 或 `R_j`）。论文说"We do not indicate the pool in the notation"；
  形式化中 pool `g` 是颜色的一部分。
- **模板与位置。** `Tmpl5` 是一个结构：pool `g`、种类 `kind`（`TKind.word long` 或 `TKind.simplex`，后者
  要求 `simp = true`）、类的序列 `seq : Fin (kind.len k J) → IntCls g`（`IntCls g` 是含于 `I_g` 的 physical
  classes）。位置 `Pos5 τ = CPos τ.kind k ⊕ Fin (τ.kind.len k J)`：`Sum.inl d` 是坐标 `d` 的位置（simplex
  template 没有 `z`），`Sum.inr i` 是 `v_{i+1}`（字母从 `0` 起编号）。
- **Table 1。** `HasCol τ s c` 表示位置集 `s` 有颜色 `c`，逐行对应 Table 1（及 simplex template 的两条）。
  框架要求着色是一个函数 `col`，于是 `col5 τ s` 取"`s` 有 `k` 个元素且存在颜色 `c` 使 `HasCol τ s c`"时的
  那个 `c`；`col5_eq_some` 说明在 `k ≥ 3`、`5J ≥ 2k` 时 `col5 τ s = some c ↔ HasCol τ s c`（需要"at most
  one colour"，即 `HasCol.unique`）。
- **placements。** `mkPl α τ x w` 是由 cell `x = (r, z)` 与顶点序列 `w` 给出的 placement（坐标 `d` 的位置映到
  `x` 的坐标 `d`）；`placement_eq_mkPl` 说明每个 placement 都是这种形式。对 simplex template，`x` 的 `z`
  坐标无关紧要。
- **decode。** `dec5 α (s, c)`：`c = P` 时就是 `s`（`V` 的子集，经 `Sum.inl` 嵌入 `U5`）；`c = B g τ` 时是
  "`s` 中属于 `V` 的顶点 ∪ slot 的 anchors"（`anchorVerts α g τ x`，由 `s` 中的坐标读出 slot）。对辅助色
  的边，`dec5` 的值无关紧要（框架只对 main 色的 possible 边使用 decode）。Lemma 2.2 中的"`V`"是
  `(univ : Finset V).map inl`。
- **host 的辅助色边。** `haux5 α mark ω`：对每个 pool `g` 与 cell `x`，若 gap 未被 mark，则有
  `S_{t}` 色的边 `sE g long x`，其中 `long` 当且仅当 `ChosenAt ω g x`（即 `t_i(z) = 5J`）；对每个
  `v ∈ interior α g` 有 `X` 色的边 `xE g v x`（只依赖 `x` 的行）。Stage 7 中 Lemma 2.2 正是对含有这些辅助色
  边的随机 host 应用的；论文说的"Some of the edges of colour `X` will be deleted in Stage 7"属于 Lemma 2.2
  允许的"每条 line 上改动 `o(n)` 条边"。
- **条件 (i) 的形式。** `auxExtension_T5` 的假设 `hM2` 是 (M2) 对**至多 `2^K` 个 cell 组成的集合**的形式
  （`K = h(3k+5J+1)` 是一个 template 的 clones 个数的上界）：已放置的 clones 至多 `K` 个，它们决定的、
  与新 clone 的坐标所在 line 相交的 cells 至多 `2^K` 个（一个粗略但只依赖 `k, J, h` 的界，对应论文的
  "a bounded number of cells"）。`M2_finset` 把 Stage 2 中按 `Fin a₀` 编号的形式转成这个形式；把常数
  （`a₀ = 2^K`、`c₃`）与 Stage 2 的结论对接是总装的一部分，尚未做。
- **辅助的非空性假设。** `req_image`、条件 (i)、(ii) 的定理带有 `[NeZero hm] [NeZero C] [Nonempty V]`
  （用来取默认的 cell 与顶点）；在应用中它们显然成立。

### 3.14 §5 Stage 4 与 §6 的形式化约定

- **filling 是置换。** reserved row `i` 的因子 `F_i` 本身是 `V` 上的因子（`V` 的元素在这里充当 "`F_i` 的顶点"），
  一个 filling 是 `φ : Equiv.Perm V`，行在 `V` 上的拷贝是 `(F i).map φ`，windows 是 `(F i).edges` 中各条边的像
  （`winCount_eq`）。`φ` 是行 `i` 的 filling（`φ ∈ rowFills α F SA ω i`）当且仅当它把每个 unit 的前 `k-1` 个顶点
  （该 unit 的 block 的 anchors）映到 Stage 1 规定的位置 `rowAnc α i x₀ q a = α(A_{a+1}, x + b_1 + ⋯ + b_a)`
  （`mem_fills_row`）；其余 `s = n-(k-1)m` 个顶点恰好被双射地映到 `I_g`（`image_ancMap_row`），fillings 共
  `s!` 个（`card_rowFills`）。
- **biased filling 是 fillings 上的一个概率分布。** 论文的描述是两步：先取 uniform filling，再在每个 segment
  中独立地重新抽取两个 middle letters 的顺序，"a segment whose letters can form the sequences `T` and `τT`
  receives the sequence `T` with probability `(1+ε_T)/2`"。在 uniform filling 中，给定其余一切，每个 segment
  的两种顺序各有概率 `1/2` 且相互独立，所以所得分布相对于均匀分布的密度是 `∏_σ (1 + ε(φ∘σ))`。形式化中直接
  取这个分布：`fillP α F SA ω ε i φ = [φ 是 filling]·∏_{σ ∈ segs}(1 + ε(φ∘σ))/s!`，其中 `ε` 是任意满足
  `ε(τT) = -ε(T)` 的函数（`ε = 0` 即 uniform filling）。它确实是概率分布：`sum_fillP`（和为 1，对任意这样的
  `ε`）、`fillP_nonneg`（`|ε| ≤ 1` 时非负）。"All positions outside the middle pairs retain their joint
  distribution" 即 `sum_bias_sdiff`：不依赖某些 segments 的 middle letters 顺序的统计量，其期望不受这些
  segments 的偏置影响。
- **各行独立。** 联合分布是各行的 `fillP` 的乘积。Lemma 5.1 的三条性质都是 "各行的量之和的期望" 或单行的
  概率，形式化中直接写成 `∑ i, ∑ φ, fillP … i φ * X_i(φ)`；它等于乘积分布下 `∑_i X_i(Φ_i)` 的期望，这是
  `Section5.sum_prod_mul_sum`。
- **`B/M_0` 写成 `B·n/C(n,k)`**（实数；`M_0 = C(n,k)/n`），这样不需要假设 `n` 可容许。`B` 是
  `Fintype.card (RRow k J hm C)`。
- **gap 与 unit。** 行 `i` 的 gap `z` 对应满足 `unitBlock β x₀ (q+1) = z` 的 unit `q`（该 gap 在 unit `q` 的
  block 之后）；"gap 未标记" 即 `¬ IsLast q`，`t_i(z) = u q - (k-1)`，gap 中的 word 是
  `p ↦ φ(letterV q p)`。boundary window 的 slot 的 gap 是 `zOf`（`L_j` 型：该 word 的 gap；`R_j` 型：word
  之后的 block 之前的 gap，marked gap 被重定向后它是该圈第一个 block 之前的 gap）。
- **渐近量的展开。** "`J` is large" 写成三条显式假设：`4k(k-1) ≤ J`（一半的 pools 含 `T`）、
  `256k²·Kbal k ≤ η·J·k!`（`|ε_T| ≤ 1/2`）、`8(k-1)·Kbd k ≤ J·k!`（boundary windows `≤ B/(4M_0)`），其中
  `Kbd k = k^k k! 64^k`、`Kbal k = k!·4^k·2k² + 2(k-1)·Kbd k` 是式 (6.2) 的显式常数。(i) 中的 `o(1)` 是
  `Kexc k J·(E₁+Λ)/n`，`Kexc k J = 2k·k^k·J^k·k!·4^k`；(iii) 的 `Θ(n^{-t})` 的常数是 `2^{-5J}` 与 `6^{5J}`；
  (ii) 的 `Ω(1)` 是 `(c_C/2)(8J)^{-k}`（slot）与 `3Bn/(4C(n,k)) - Kexc(E₁+Λ)/n`（internal）。
- **`lemma_5_1` 的假设**（都是 Stage 1–2 的输出，尚未在总装中代入）：`RowsOK`（`k ≥ 3`、`J ≥ 2k`、
  `m = 2·(m/2)`、各 `b_1+⋯+b_{k-2}` 是 `Z_m` 的单位〔`isUnit_bsum`〕、每行的 units 的分配合法〔`stage2`〕）；
  `2Jm ≤ n < 4Jm`（`exists_m`）、`n ≥ 20J`；`h_i ≥ ηn`（式 (5.1)，`exists_retained`）；每行 exceptional pieces
  的顶点数 `≤ E₁`，且 `(k-1)m + E₁ ≤ ηn/2`（`stage2` 给出 `E₁ = (10J+k-1)ν + 5J - 2k = o(n)`）；`B ≤ n^{k-1}`；
  (M1) 对 `c` 方向的 line 的界 `Λ`（`stage2` 的 (M1)，取 `dir = Dir.c`）。
- **(ii) 与式 (5.8) 用 windows 表述。** internal encoding 的 mass 写成 `intWin ε e`（等于 `e`、不含 anchor、
  非 exceptional 的 windows 的期望个数）；slot `σ = (g, τ, z, (b_a)_{a ∈ coordPos τ})` 处、字母集为 `E` 的
  encoding 的 mass 写成 "在 slot 出现且 gap 未标记的 `m_σ` 行上，slot 处的 boundary window 的字母集等于 `E`
  的概率之和"（`slot_mass`）。这与论文中 mass 的定义（"the expected number of these placements … which
  contain `f`"）之间还差一层字典，见第 4 节。
- **与论文证明的一处写法差异。** exceptional 的 boundary windows 的贡献，论文经由 "slots 的个数有界" 与
  式 (5.7) 估计；形式化中直接数 (pool, 坐标, gap) 三元组（`card_slot_triples_le`）并乘以 (M1) 的界 `Λ`，
  思路相同，省去了经过 `m_σ` 的一步。
- `μ_0`、`D`、`ε_T`、`N(T)` 对所有集合 / 所有序列都有定义，但只在 `k`-子集 / 各项互不相同的序列上使用；
  `ζ(T) = 0` 当 `T` 有重复项，`ε_T` 在 `N(T) = 0` 时按 Lean 的约定为 `0`（在 `lemma_5_1` 的假设下 `N(T) > 0`）。

---

## 4. 未形式化部分及原因

| 内容 | 说明 |
|---|---|
| Lemma 3.2 的证明：§5 Stage 3 中剩下的两小块 | (a) "possible" 的逆方向：`V` 的每个（含于某个 `I_g` 的）`k`-子集上的 `P` 色边、每个 slot 与 `I_g` 的每个 `(k-j)`-子集给出的 `L_j`/`R_j` 色边都是 possible 的（需要构造一个在指定位置含有指定字母的 word；Stage 7 的权与 nomination 会用到）。(b) 把 Stage 2 的 (M2)（常数 `a₀ = 2^K`）代入 `auxExtension_T5` 得到带显式常数 `c₃` 的条件 (i)，以及 `RandomHostSetting` 的其余字段（类的大小 `Θ(n)` 已有精确值；`π_f` 属于 Stage 7）。这两块都放到后面相应的阶段 / 总装去做 |
| §5 Stage 4 中剩下的一块：filling 决定的 placements 与 mass 的字典 | 论文 Stage 4 第一段的后三句："The filling determines a placement of a word template for every gap which is not marked … and a placement of a simplex template for each of the `s_i` cycles of length `k+1` … The windows which are not exceptional are precisely the windows described by the edges of main colours of these placements. The *mass* `μ_f` of an encoding `f` is the expected number of these placements … which contain `f`."  需要：用 `plOf`（第六轮）定义这些 placements；用 `mem_pEdges_mkPl` 证明它们的 main 色边经 `dec5` 恰好给出非 exceptional 的 windows；从而把按 placements 定义的 `μ_f` 等同于本轮的 `intWin`（internal encoding）与 `slot_mass`（slot 处的 encoding）。这是 Stage 7（条件 (iii) 的权）要用的形式，放到 Stage 7 之前做。目前 Lemma 5.1 (ii) 与式 (5.8) 是对这两个 window 量证明的 |
| §5 Stage 5（"we choose the roles of the vertices of `H` in this construction and embed a small number of exceptional pieces one vertex at a time"） | 用 Lemma 2.5（已证明）；这里才选定 `α` |
| §5 Stage 6（"we reduce the integer span condition to a count of edges"） | 用 Lemma 2.3（已证明）与 (M2) |
| §5 Stage 7（"we choose the host at random, pack the rows that are not reserved and complete the proof"） | 用 Lemma 2.1、2.2（作为假设）；条件 (iii) 的权来自 Stage 4 |
| Lemma 3.2 的总装 | 目标：`Lemma_2_1 → Design.Lemma_2_2 → Lemma_2_4_i → Lemma_2_4_iii → Lemma_3_2`（以及证明 Lemma 5.1 所需的工具）。包括把 retained rows 的两种情形（第 3.12 节）合成一个 ε–n₀ 陈述，以及把式 (3.1) 代入 `Cof_bounds` |
| Lemma 2.4 的证明（§2） | 需要 bounded differences（McDiarmid）不等式；本工程所用的 Mathlib 版本中有 Hoeffding 引理与 Azuma–Hoeffding 不等式，没有 McDiarmid。另外 (iii) 的证明用连续的 score 生成随机子集，需要一段测度论。§4 只用到 (i) 与 (iii) |
| §9：由 Thm 9.1 推出 Lemma 2.1；由 Thm 9.2 推出 Lemma 9.3；由 Lemma 9.3、2.4 推出 Lemma 2.2 | 依赖 Thm 9.1、9.2 以及 Lemma 2.4；Lemma 9.3 的证明还要把模板系统翻译成 Keevash 的 labelled complex 语言 |
| Thm 9.1、9.2 | 外部引用结果（Ehard–Joos；Keevash）。`Section9.lean` 给出了陈述的转写，供后续把它们作为假设使用；这两个陈述尚未被任何形式化证明使用，使用前请对照原文复核 |

如实地说：上表合起来仍是论文的相当大的一部分（§5 的 Stage 5–7 与总装、§9 与 Lemma 2.4 的证明）。§5–§6 是
论文中最长的部分：已完成的 Stage 1–4 与 §6 约 12000 行；剩下的 Stage 5（exceptional pieces 的嵌入）、
Stage 6（integer span 条件）、Stage 7（随机 host 与读出分解）和总装估计与已完成的部分同一量级，还需要若干轮。
推进顺序是（Stage 4 的字典 →）Stage 5 → Stage 6 → Stage 7 → 总装，每一步都以前面各步为基础。
另外仍建议作者复核第 3.9 节的四条工具引理的陈述（它们是 Lemma 3.1 的假设，将来也是 Lemma 3.2 的假设）。

---

## 5. 公理审计

`lake env lean scripts/Audit.lean` 的结果（第七轮：共 177 条，其中 167 条只依赖标准公理，10 条额外依赖 `sorryAx`）：

- 只依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`：
  `theorem_1_2_of_lemmas`、**`Section4.lemma_3_1_of_tools`**、
  **`Section4.section4Construction_of_tools`**、`Section4.lemma_3_1_of_construction`、
  `Section4.exists_reserved_sets`、`Section4.randomHostSetting_T4`、`Section4.auxExtension_T4`、
  `Section4.decodeInjective_T4`、`Section4.weightCondition_T4`、`Section4.isRandomSubgraph_XS`、
  `Section4.isRandomSubgraph_XL`、`Section4.isRandomSelection_sel4`、
  `Section4.construction_of_outcome`、`Section4.param_estimates`、`Section4.assign_estimates`、
  `Section4.rho_bounds`、**`Section6.lemma_5_1`**、**`Section6.exists_biased_filling`**、
  `Section6.expWin_epsT`、`Section6.expWin_eq`、`Section6.bdWin_bias_eq`、`Section6.bdWin_le_quarter`、
  `Section6.excWin_bias_eq`、`Section6.excWin_le`、`Section6.intWin_ge`、`Section6.prob_bwLet`、
  **`Section6.slot_mass`**、`Section6.slot_mass_ge`、`Section6.word_prob`、**`Section6.NT_ge`**、
  `Section6.NT_tau`、`Section6.epsT_tau`、`Section6.abs_epsT_le`、**`Section6.sum_Dfun_eq_zero`**、
  **`Section6.abs_Dfun_le`**、`Section6.expWin_zero_eq`、`Section6.bdWin_zero_le`、`Section6.sum_fillP`、
  `Section6.main_term_le`、`Section6.bd_term_le`、**`Section6.exists_zeta`**、`Section6.swap_eq_halves`、
  `Section6.rep_map`、`Section6.sum_bias_sdiff`、`Section6.sum_fills_biasW`、
  `Section6.sum_bias_window_inv`、`Section6.sum_bias_windows`、`Section6.sum_bias_word`、
  `Section6.card_window_le`、`Section6.card_window_eq`、`Section6.card_free_window`、
  `PermCount.card_perm_extending`、`PermCount.card_perm_tuple`、`PermCount.card_fill_image`、
  `Section5.sum_prod_mul_sum`、`Section5.card_slot_triples_le`、`Section5.bwTgt_row`、`Section5.zOf_inj`、
  `Section5.zOf_mem_marked`、`Section5.winCount_eq`、`Section5.UnitData.row_unif_windows`、
  `Section5.UnitData.row_bd_le`、`Section5.UnitData.upos_mem_uwin`、`Section5.UnitData.uwin_inj`、
  `Section5.UnitData.sum_edges`、`Section5.UnitData.card_bdEdges`、
  `Section5.UnitData.disjoint_ancSrc_of_notMem_bdEdges`、`Section5.UnitData.segSys`、
  `Section5.UnitData.edge_inv`、`Section5.UnitData.bwin_inv`、`Section5.UnitData.excWin_inv`、
  `Section5.UnitData.card_excVerts`、`Section5.UnitData.sum_letters_add`、
  `Section5.UnitData.sum_bias_word_row`、**`Section5.auxExtension_T5`**、**`Section5.decodeInjective_T5`**、
  `Section5.haux5_possible`、`Section5.M2_finset`、`Section5.req_image`、
  `Section5.card_encodings_le`、`Section5.dec5_spec`、`Section5.dec5_bE`、
  `Section5.possible_main`、`Section5.mem_pEdges_mkPl`、`Section5.placement_eq_mkPl`、
  `Section5.HasCol.unique`、`Section5.col5_eq_some`、`Section5.card_cl5_phys`、
  `Section5.card_cl5_dir`、**`Section5.stage2`**、`Section5.exists_choices`、`Section5.M1_event`、
  `Section5.M2_event`、`Section5.qRow_marked_le`、`Section5.mslot_le`、`Section5.le_mslot`、
  `Section5.exists_retained`、`Section5.exists_m`、`Section5.Cof_bounds`、
  `Section5.exists_reserved`、`Section5.dOf_spec`、`Section5.dOf_bounds`、
  `Section5.card_excVerts_rowUnits_le`、`Section5.rowUnits_valid`、`Section5.rowMarked_translate`、
  `Section5.unitsLen_unitLen`、`Section5.UnitData.edges_eq`、`Section5.UnitData.cycEdges_eq`、
  `Section5.UnitData.upos_ulen_add`、`Section5.UnitData.upos_inj`、
  `Section5.UnitData.card_excVerts_add_le`、`Section5.Distr.start_N`、`Section5.Distr.next_bijOn`、
  `Section5.isUnit_bsum`、`Section5.existsUnique_unitBlock`、`Section5.slotAnchors_injective`、
  `Section5.card_slotRows`、`Section5.card_pools_not_interior`、`Section5.card_interior`、
  `FinProb.coord_events_concentration`、`FinProb.coord_tests_bound`、`FinProb.μ_box`、
  `FinProb.iIndepFun_coord`、
  `Section4.integerSpan_host4`、`Section4.swap_mem_lattice`、
  `Section4.hasFactorDecomposition_of_design`、`Section4.isCopy_union_cycles`、
  `theorem_1_1_of_theorem_1_2`、`corollary_1_3_of_theorem_1_2`、
  `proposition_1_5`、**`proposition_1_4`**、`proposition_1_4_of_construction`、
  `prop14Construction`、`exists_good_partition`、`exists_blocking_factors`、
  `Exchange.lemma_2_3_i_ii`、`Exchange.lemma_2_3_i_ii_iii`、`Exchange.lemma_2_3_iv`、
  **`Greedy.lemma_2_5`**、`Greedy.lemma_2_5_quantitative`、`Greedy.sum_seqProb`、
  `wN_eq_one_div_M₀`、`example_no_decomposition`、
  `ExampleFU.isDecomposition_FU`、`ExampleFU.example_F2d`、
  `ExampleFU.example_F2d_no_decomposition`、`admissible_of_hasFactorDecomposition`、
  `minCodegree_add_maxCodegree_kCompl`、`Admissible.k_mul_M₀`、
  `TightCycleFactor.isRegular_edges`、`TightCycleFactor.card_edges`、`isWreathFamily_cycEdges`、
  `IsWreath.degree_singleton`、`IsWreath.isRegular_one_of_dvd`、
  `wreathEdges_eq_cycEdges_of_coprime`、`cycEdges_succ_eq_powersetCard`、
  `bailey_stevens_of_theorem_1_1`、`ehard_joos_of_theorem_1_1`、
  `decomposition_into_copies_of_theorem_1_2`、`admissible_prop_1_4`、
  `no_decomposition_of_blocked_edge`。
- 额外依赖 `sorryAx`：`Open.lean` 的 `lemma_2_1`、`lemma_2_2`、`lemma_2_4_i`、`lemma_2_4_iii`、
  `lemma_3_2`（它们本身就是 `sorry`），以及由它们推出的 `lemma_3_1`、`theorem_1_2`、`theorem_1_1`、
  `corollary_1_3`、`bailey_stevens`。
- `Lemma_2_1`、`Lemma_2_4_i`、`Lemma_2_4_ii`、`Lemma_2_4_iii`、`Design.Lemma_2_2`、
  `Design.Lemma_9_3` 是类型为 `Prop` 的**定义**（陈述），不是定理：它们没有断言任何东西，因此不出现
  `sorryAx`，但也**没有被证明**。`lemma_3_1_of_tools` 把其中四条作为显式假设，所以它本身不依赖
  `sorryAx`。
