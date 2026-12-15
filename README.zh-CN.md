# Entmax 加性噪声表示的完整分类

对正整数 n 和实数 r ≥ 1，存在一份固定的联合概率分布，可以在任意归一化输入 u 上通过取 u + ε 的最大项精确实现 entmax，当且仅当 n ≤ ⌊r⌋ + 2。取 α = 1 + 1/r 时，u 为原始 logits 除以 r。定理使用归一化输入。噪声允许相关，分布可以是奇异的。

## 直接检查命题

- [Entmax/Ties.lean](Entmax/Ties.lean) 给出 strictMax、weakMax、ExactNoise、TieBounds 的定义。
- [Entmax/Classification.lean](Entmax/Classification.lean) 给出 entmax_iff 和 entmax_ties_iff。两个方向均在项目内证明。
- [Audit.lean](Audit.lean) 打印关键定义、定理类型和公理依赖。[audit.txt](audit.txt) 和 [replay.txt](replay.txt) 记录本地检查。

ExactNoise 的量词顺序是先选一份概率测度 μ，再对每个输入 u 选一个实数阈值 τ，使所有 (max (uᵢ − τ) 0)^r 加起来为 1。每个选项严格胜出和达到最大值的概率都等于该项。因此对每个固定输入，发生最高分并列的概率为零。

TieBounds 只要求目标概率位于严格胜出概率和达到最大值的概率之间。任意打平规则都必须满足这个条件。引理 ties_equal 用分数的连续性把这两个界压到相等。代码没有假定独立噪声或密度，也没有形式化具体采样程序、近似误差下界或首创性。

## 证明路线

1. coefficient_positive、inversion 和 full_mixed_positive 处理任意阶形式幂级数和全部选项活跃的区域。contrast_nonneg 把结论推广到包含活跃集切换的长方体。
2. Grid 与 CDF 从有限网格和概率测度的紧致性构造同一份锚点分布。simultaneous 比较期望最小成本与阈值势函数，从一个选项推广到所有选项。内部成本变量等于归一化分数的相反数。
3. 反向取 k = n − 2。PackingGrid、PackingBound、Necessary 在每个正整数网格尺度 m 构造 m^k 个两两交集为零测集的事件。每个事件的概率至少为 (1 / ((k+1) m (k+2) r))^r。总概率至多 1，故 k ≤ r。单项情况直接证明。

## 复查

本地使用 Lean 4.33.1 和已有 mathlib v4.33.1 编译缓存，以 lean -o 按依赖编译，再执行 lean Audit.lean 和 leanchecker -v Entmax。mathlib 提交为 0df444a360eaa60ab8c11dca51a86af692955474。内核重放使用同一 Lean 工具链。公理审计的顶层输出只有 propext、Classical.choice、Quot.sound。

在有 elan、Git 和网络的机器上解压源码包，进入含 lakefile.toml 的目录后，可按以下命令复查。首次获取依赖和编译可能较久。此处列出标准 Lake 流程，本地使用的是上述已有依赖缓存。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Entmax
```

源码包不含本地编译产物。Lean 检查证明与形式化命题之间的关系。文献对照和同行评审需另行进行。
