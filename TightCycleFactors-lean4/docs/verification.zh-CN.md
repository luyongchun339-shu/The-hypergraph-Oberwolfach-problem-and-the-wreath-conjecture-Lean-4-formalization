# 论文的 Lean 核验记录

**在下表列明的外部定理成立的前提下，Lean 已验证论文定理 1.1、1.2 和推论 1.3。** 引理 3.2 和设计判据 9.3 均已在项目内证明。命题 1.4、1.5 及引言中的反例不依赖这三项外部结果。

## 一、主定理的假设

[主定理入口](../TightCycleFactors/Main.lean)给出以下类型。大写名称是命题，小写名称是证明该命题的定理。下表中的名称均属于命名空间 `TCF`。

| 结论 | 外部结果 | 在项目内的证明 |
| --- | --- | --- |
| `theorem_1_2` | Ehard–Joos、Keevash | [第 3 节](../TightCycleFactors/Section3.lean)把问题归约到引理 3.1 和 3.2，两条分支均已证明。 |
| `theorem_1_1` | Ehard–Joos、Keevash | [第 7 节](../TightCycleFactors/Section7a.lean)从定理 1.2 得到完全超图的指定列表分解及部分打包的扩张。 |
| `bailey_stevens` | Ehard–Joos、Keevash | [特殊情形](../TightCycleFactors/Consequences.lean)令各因子都是紧 Hamilton 圈。 |
| `corollary_1_3` | Ehard–Joos、Keevash、RRS | [第 7 节](../TightCycleFactors/Section7b.lean)证明 wreath 分解及其扩张。 |
| `proposition_1_4`、`proposition_1_5` | 无 | [命题 1.4](../TightCycleFactors/Section8c.lean)和[命题 1.5](../TightCycleFactors/Section8b.lean)均有独立构造。 |

外部定理均以参数传入。点击下表中的名称可以查看 Lean 接受的**完整命题**。论文转述和原始文献之间的对应关系仍需数学阅读判断，项目没有形式化外部论文的证明。

| 形式化命题 | 取用的数学内容 | 文献 |
| --- | --- | --- |
| [`EhardJoos_Theorem`](../TightCycleFactors/Section9.lean#L111) | 稿件定理 9.1。给定满足典型性条件的宿主图、满足规模和度数条件的图族及顶点测试器，得到同时满足测试器估计的边不交打包。 | [Ehard–Joos，定理 1.6 的顶点测试器特例](https://arxiv.org/pdf/2011.05359#page=5) |
| [`Keevash_Theorem`](../TightCycleFactors/Section9.lean#L347) | 稿件定理 9.2。带标号复形满足群作用、初等性、整线性组合、正则性和可扩展性等条件时，得到分子分解。 | [Keevash，The existence of designs II，v1 定理 3.1](https://arxiv.org/pdf/1802.05900v1#page=18) |
| [`RRS_Theorem`](../TightCycleFactors/Statements.lean#L172) | 对固定的 `k ≥ 3` 和正数 γ，当顶点数充分大且最小共度至少为 `(1/2 + γ)n` 时，存在紧 Hamilton 圈。 | [Rödl–Ruciński–Szemerédi，An approximate Dirac-type theorem for k-uniform hypergraphs](https://rucinski.home.amu.edu.pl/papers/84.pdf#page=1) |

## 二、从外部定理到两条分支

从[基本定义](../TightCycleFactors/Basic.lean)和[定理陈述](../TightCycleFactors/Statements.lean)可以核对量词、整除条件、顶点数与因子数。与 v7 原包相比，两个文件保持不变。[第 2 节陈述](../TightCycleFactors/Section2Statements.lean)、[设计判据](../TightCycleFactors/Design.lean)和[第 9 节陈述](../TightCycleFactors/Section9.lean)只更新了文件开头的状态说明。

1. **打包引理 2.1。** [典型宿主上的打包](../TightCycleFactors/PackingDense.lean)验证 Ehard–Joos 定理所需的规模、度数、边数和测试器限制。不同图的顶点副本由索引区分，重复顶点的序列权重置零。[打包证明](../TightCycleFactors/Packing.lean)再应用引理 2.4(i) 的集中界。
2. **设计判据 9.3。** [补齐标号](../TightCycleFactors/KLabels.lean)时给每个模板分配独立的标号块，加上孤立标号，使每个顶点类均有代表且标号总数大于均匀度。无边模板对宿主向量的贡献为零。随后验证[轨道与原子](../TightCycleFactors/KOrbitAtoms.lean)、[初等性](../TightCycleFactors/KAtoms.lean)和[整线性组合](../TightCycleFactors/KSpan.lean)。原放置的权重在所有补齐方式之间[均分](../TightCycleFactors/KWeights.lean)，从而保持每条边的权重和并得到[正则性](../TightCycleFactors/KRegular.lean)。逐个扩展克隆点给出[可扩展性](../TightCycleFactors/KExt.lean)。[最后的推导](../TightCycleFactors/KProof.lean)选定参数，应用定理 9.2 并从分子分解恢复模板分解。
3. **补全引理 2.2。** [补全证明](../TightCycleFactors/CompletionProof.lean)把随机选择的扩展、权重及每条线少量改动后的稳定性归约到引理 9.3。[有界差分估计](../TightCycleFactors/BoundedDifferences.lean)也在项目内证明。
4. **引理 3.1。** [第 4 节](../TightCycleFactors/Section4Proof.lean)解决某一固定圈长频繁出现的情形。[引理 2.4(iii)](../TightCycleFactors/RandomTests.lean)采用三值标记和行内置换对称性证明均匀抽样，再使用引理 2.4(i)。
5. **引理 3.2。** [第 5 节的最后一步](../TightCycleFactors/StageFinal.lean)把长圈分支归约到引理 2.1、2.2。[Open.lean](../TightCycleFactors/Open.lean)代入前述证明，得到原版的 `Lemma_3_2`。

## 三、引理 3.2 的关键细节

[选行和网格](../TightCycleFactors/StageRecoverRows.lean)与[参数安排](../TightCycleFactors/StageRecoverSetup.lean)从引理的原始假设出发。[试验分布](../TightCycleFactors/Section6Mass.lean)和[放置总质量](../TightCycleFactors/StageTotalMass.lean)给出权重估计。第 5 阶段同时控制各个固定的 `(k−1)` 元集合所关联的边数，得到[稀疏重标号与例外部分的嵌入](../TightCycleFactors/StageExcAssemble.lean)。第 6 阶段比较辅助色边的重数和剩余顶点度数，得到[打包后的整数张成条件](../TightCycleFactors/StageCompareDegree.lean)。

第 7 阶段采用有限随机标记，以下是与稿件证明写法不同的地方。

- 对边界编码 `f` 使用[概率](../TightCycleFactors/StageThinRates.lean) `(1+d)μ_f`。其中 `d` 是按误差要求选取的小正数。为打包预留概率后，余下的概率交给内部编码。每个被选编码以概率 `2d` [标记为可删](../TightCycleFactors/StageThinLaw.lean)。
- 对目标数为 `t` 的槽位，在删去不可用的边之前，选中总数的期望为 `(1+d)t`，未标记数的期望为 `(1−2d)(1+d)t ≤ (1−d)t`。由集中界和不可用边数的上界，可以让所有槽位同时满足“可用且未标记的数目至多为 `t`，可用且选中的数目至少为 `t`”。于是保留前者，从后者中[补足到恰好 t 个](../TightCycleFactors/StageThinRound.lean)。
- [联合事件](../TightCycleFactors/StageThinFamily.lean)还要求打包和稳健补全同时成功，并限制每条线上的标记数。[扰动估计](../TightCycleFactors/StageThinPerturb.lean)保证调整后的宿主仍适用补全引理。最后从模板分解[恢复指定因子分解](../TightCycleFactors/StageRecoverAssembly.lean)，再[撤销重标号](../TightCycleFactors/StageRecoverTransport.lean)。

因此验证的对象是论文相应的数学结论。上述证明改写保留了原命题，Lean 没有逐句核验稿件使用的每一个中间论证。

## 四、复现与审计

本次在 macOS arm64 上使用 Lean 4.37.1 和 Mathlib v4.37.1。项目自身从空构建目录编译，第三方依赖使用缓存。[依赖清单](../lake-manifest.json)锁定各依赖的提交。

| 检查 | 本机结果 |
| --- | --- |
| `lake --wfail build` | 142 个项目模块，含总入口，零警告。 |
| [`scripts/Check.lean`](../scripts/Check.lean) | 检查主要定理的精确类型，遍历 4,950 个声明的公理依赖。其中 3,904 个属于定理声明，含 Lean 自动生成的声明。 |
| [`scripts/Audit.lean`](../scripts/Audit.lean) | 列出 215 个声明的公理依赖及主要定理类型。见[构建与审计日志](verification.log)。 |

`#print axioms` 追踪公理依赖。全项目检查只允许 `propext`、`Classical.choice` 和 `Quot.sound`，因此引入 `sorryAx` 或自定义公理都会导致检查失败。外部结果是定理参数，须同时看 `#check` 及相应命题的定义。日志中[主定理和两条引理的类型](verification.log#L145-L149)可直接查阅。

安装 Git 和 [Elan](https://github.com/leanprover/elan) 后，在含 `lakefile.toml` 的目录运行以下命令。

```sh
lake exe cache get TightCycleFactors
sh scripts/verify.sh
```

[GitHub Actions](../.github/workflows/lean.yml)已配置为在推送和拉取请求时构建并运行两份检查脚本。本次记录来自本机。

本次还运行了下面的附加检查。Lean 自带的 `leanchecker` 用同一内核在各模块的导入环境中重新检查编译后的声明，142 个模块全部通过，退出码为 0。可在[日志末尾](verification.log#L379)查阅逐模块输出。这一步未纳入常规 CI。

```sh
LEAN_NUM_THREADS=2 lake env leanchecker --verbose TightCycleFactors
```
