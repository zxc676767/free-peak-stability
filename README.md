# 信息量的正态逼近与自由峰值稳定性

[主文 PDF](Manuscript.pdf) · [主文源码](Manuscript.tex) · [合订本](Research.pdf) · [完整工程 ZIP](https://github.com/zxc676767/free-peak-stability/archive/refs/heads/main.zip) · [主文核对表](Coverage.md)

[全量重新编译、16 批审计和重放](Fresh.md) · [投稿前复核与文献对照](Review.md) · 主文共 49 页，采用单文件 pdfLaTeX 源码，保留作者栏待填。合订本共 201 页。

[补稿逐项核对](Extra.md)列出合订本其余 20 篇的 108 个编号条目与独立第 7 节补稿的三项声明。高维早期稿的部分引理带有额外假设。未找到 HPBounds 三个编号结果的同范围 Lean 证明。第 21 篇给出的全局极限使用另一种变分公式。

## 定理 7.3 的最佳常数与渐近取等条件

对任意 $n\ge1$ 维对数凹概率密度 $f$，设 $X\sim f$，$v=\operatorname{Var}(-\log f(X))>0$。令 $D$ 为标准化信息量与标准正态的 Kolmogorov 距离。[定理 7.3](Manuscript.pdf#page=21) 给出

$$
D<C_*(n^{-1/2}+1-v/n),\qquad 0.53039086412<C_*<0.53039086413.
$$

这是两个误差项之和的最小公共系数。每个有限维输入都严格小于上界。当且仅当维数趋于无穷且标准化信息量弱收敛到指定的标准化截断指数律时，距离与括号内误差的比值趋向该系数。此时信息方差趋于零。若 $v>\sqrt n$，该比值至多为 $0.53$。

- [精确公式、极限律、逐步复核与文献对照](SharpConstant.md)
- [高方差区间的构造](Z9Close.lean) · [最优性和渐近分类](Z9Result.lean) · [原密度的最小常数、逐维上确界和完整渐近分类](Z9Raw.lean)
- [第 15 批索引](Section73Index.tsv)和[第 16 批索引](GlobalIndex.tsv)共列出 174 个模块的 2,169 条公开命题和 204 项定义、结构或归纳类型。公理审计见[第一部分](logs/section73-audit.log)和[第二部分](logs/global-audit.log)，内核重放见[第 15 批](logs/proof-replay15.log)和[第 16 批](logs/proof-replay16.log)。

## 两项最优阶与定理 7.4

[定理 7.3](Manuscript.pdf#page=21) 同时证明维数项和亏损项的阶分别最优。[定理 7.4](Manuscript.pdf#page=34) 对每个 $0<\beta<1$ 构造同一个对数凹过程，使每个前缀的方差精确等于 $\beta n$。在一条严格递增子序列上，标准化信息量收敛到方差为一、三阶矩为正的非高斯律。

这部分的[逐步复核](Section7.md)对应[第 14 批索引](Section7Index.tsv)、[命题签名](logs/section7-statements.log)、[公理审计](logs/section7-audit.log)和[内核重放](logs/proof-replay14.log)。

## 自由峰值稳定性的全局锐常数与极值形状

[合订本第 21 篇](Mixed.pdf)给出了自由峰值模量的精确变分公式和极值序列的充要条件。它位于[论文合订本](Research.pdf)的第 196 至 201 页。[第 21 篇定理索引](Supplement.md)对应 117 个新模块、353 条公开命题和 59 项定义或结构。主文第 1 至 8 节的对应关系见[主文核对表](Coverage.md)。

### 结论

设实际维数 n ≥ 2，1+ns > 0。对上半连续的 s 凹概率密度 f，Δ(f) 是信息方差亏损。D(f) 是它到所有满足极值均值条件的同类密度的总变差距离下确界，比较密度的峰高可以自由变化。记 M(ε) 为 Δ(f) ≤ ε 下 D(f) 的上确界。Lean 中的维数参数为 m = n − 2。

$$
\lim_{\varepsilon\downarrow0}\frac{M(\varepsilon)}{\sqrt{\varepsilon}}
=C_{n,s}
=\sup_{A,z,X}\frac{V_{\partial}(A,z;X)}{2|A|\sqrt{Q_A(X)}}\in(0,\infty).
$$

A、X 都是有内部的紧凸多面体，z ∈ A，Q 为正。V∂ 是[补充稿式 (1.1)](Mixed.pdf)中所有面的共同拟合最小值，接触面与非接触面的负余量采用不同权重。Q 由体积多项式的前两阶导数给出。

- [BEZ.sharp](BEZResult.lean) 在同一结论中给出正性、上下极限相等和真实模量的右极限。[BEJ.supremum](BEJResult.lean) 证明测试体也可限制为多面体。公式不含未知密度模量或其极限。
- [BEJ.envelope_supremum](BEJEnvelope.lean) 进一步把 X 限制为仅用 A 的各面法向构成的半空间交。固定 A 后，只需选择有限个支撑值。替换保持各面价格不变且能量不增。[BEJ.envelope_shape_iff](BEJEnvelope.lean) 证明这一限制保留全部极值形状。
- [BEK.criterion](BEKResult.lean) 给出完整的子列判据。每条子列都能再抽出一个正能量框架，模型取到全局值，高度预算用尽，拟合损失除以亏损平方根趋零。给定外部预算时，[BEK.budget_iff](BEKResult.lean) 还要求实际亏损与预算之比趋于一。
- [BEZ.classification](BEZResult.lean) 和 [BEZ.all_heights](BEZResult.lean) 给出形状的双向分类。归一化后的凸体和标记能由真实渐近极值序列实现，当且仅当能用上式中比值趋向 C 的带标记多面体对逼近。[BEK.geometric](BEKResult.lean) 与 [BEK.dichotomy](BEKShape.lean) 进一步刻画固定极值迹上的所有最优标记。

这是精确的变分解。尚未将 C 化为仅含 n、s 的初等表达式，也没有证明有限面数即可取得上确界。分类由几何逼近给出，并未列出所有极值体的显式外形。早期稿件及推导笔记的待办说明保留作历史记录，以本页及[证明范围](Scope.md)为准。

## 复现

[Results.lean](Results.lean) 按阅读顺序输出核心定义、主要命题和关键定理公理依赖。无需本地安装 Lean 即可查看[该命令的输出](logs/results.log)。

本版使用 Lean 4.19.0。mathlib 的版本固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。归档不含构建缓存。进入解压后的项目根目录，使用 Python 3.11 或更高版本进行文件校验。Lean 构建需要依赖缓存或网络。

```powershell
python CheckBundle.py
lake exe cache get
lake build
lake env lean Results.lean
lake env lean ProofAudit.lean
lake env lean EnvelopeAudit.lean
lake env lean Section7Audit.lean
lake env lean Section73Audit.lean
lake env lean GlobalAudit.lean
lake env lean Replay1.lean
lake env lean Replay2.lean
lake env lean Replay3.lean
lake env lean Replay4.lean
lake env lean Replay5.lean
lake env lean Replay6.lean
lake env lean Replay7.lean
lake env lean Replay8.lean
lake env lean Replay9.lean
lake env lean Replay10.lean
lake env lean Replay11.lean
lake env lean Replay12.lean
lake env lean Replay13.lean
lake env lean Replay14.lean
lake env lean Replay15.lean
lake env lean Replay16.lean
lake env lean Statements.lean
lake env lean Definitions.lean
lake env lean Section7Statements.lean
lake env lean Section7Definitions.lean
lake env lean Section73Statements.lean
lake env lean Section73Definitions.lean
lake env lean GlobalStatements.lean
lake env lean GlobalDefinitions.lean
```

当前工程共 3,254 个证明模块、12,884 条公开命题，主文共 29 个编号结果。公开命题数包含区间验证生成的 1,383 条逐盒定理。所有仓库 Lean 文件均在独立目录重新编译。16 批公理审计和内核重放的逐项范围、编译器辅助声明和复现方式见[本次记录](Fresh.md)。主文的[第 1 至 4 节](Check14.md)、[第 5 至 7 节](Check57.md)及[第 8 节](Check8.md)附有独立的逐条对应说明。

[检查脚本](CheckBundle.py)校验文件、命题索引与审计记录。重新检查证明可使用上面的 Lake 命令或按[独立构建流程](Fresh.md)运行。用 pdfLaTeX 编译 [Manuscript.tex](Manuscript.tex) 至交叉引用稳定。有 pypdf 和 reportlab 时可运行 [Assemble.py](Assemble.py) 更新合订本。
