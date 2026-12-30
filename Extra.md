# 合订本与独立补稿的 Lean 核对

主文的 29 项见[主文表](Coverage.md)。[合订本](Research.pdf)还收录了按研究阶段排列的 20 篇补稿，合计 104 项定理、命题及引理和 4 条编号注记。下表按文件分组，逐项对照数学结论、假设和 Lean 入口。文中的辅助推导、数值计算与内核证明分开说明。

| 范围 | 文件 | 条目数 |
|---|---|---:|
| [一维、平面与高维公式](ExtraA.md) | FreePeak、FreeGeometry、EqualityPlane、PlanarStability、HigherPeak、HPBounds | 29 |
| [紧性、对偶、截面与构造](ExtraB.md) | HPCompact、HPEquality、Tents、Cones、Secant、Prisms、Trapezoid | 29 |
| [极限与恢复](ExtraC.md) | Levels、Height、Boundary、Joint、Median、Mixed、Normals | 50 |

## 证明范围

1. 早期稿中对研究进度的描述仅指该文的路线。[第 3 篇](FreeGeometry.tex)更新了二维锐界的验证说明。第 11 篇[定理 2.1](Secant.tex)显式沿用定理 1.1 的小亏损条件，正亏损情形用 [JS.near_cross](JSSecant.lean)，零亏损见正文的单独讨论。[第 12 篇](Normals.tex)命题 3.3 的全高度结论在[第 13 篇](Height.tex)命题 2.1 中由另一种方法补齐。
2. 第 5 篇 [HigherPeak](HigherPeak.tex) 的棱公式与有理顶点化简，以及第 6、7 篇的部分极坐标紧性和对偶论证，仍须按各自假设阅读。以几何归约或提取条件为前提的形式定理本身不能保证这些条件对任意输入成立。要求扰动体有正体积的结果也不能直接用于低维扰动体。
3. [第 21 篇](Mixed.tex)以另一套多面体变分公式给出自由峰值极限。[BEZ.sharp](BEZResult.lean) 和 [BEZ.global](BEZGlobal.lean) 所用的测试体、能量、上确界及极值判据见[范围说明](Scope.md)。这并不逐项认证第 5 至 7 篇的早期归约。

## 独立的第 7 节证明补稿

[Threshold.tex](Threshold.tex) 单独收录，未计入上述 20 篇。它有三个未编号的 Claim，与主文第 7.1 条、注记 7.2 对读。

| 声明 | 核对结果 |
|---|---|
| 正态逼近 | [QG.gamma_error](QGGamma.lean) 给出 $4+6/K$，[QS.two_sided](QSTwo.lean) 使用正窗口。[QS.optimized](QSOptimize.lean) 的系数为 $(4+6/K)+1/K+1+(2+2/K)=7+9/K$，其中 $K=\sqrt{2\pi}$。[QC.threshold](QSThreshold.lean) 量化常数的存在。这里是亏损的三分之一次幂，与定理 7.3 的锐线性界有别。 |
| 指定峰值和方差 | $0<\beta<1$。[QF.fourth_bound](QFWidth.lean) 和 [QF.tuned](QFTune.lean) 提供截断。[QC.finite_counterexample](QFCounter.lean) 先固定端点上界与正距离下界，再对每个正维数和正峰值取密度，方差恰为 $\beta n$。显式 $M=1+\sqrt{27/(1-\beta)}$ 见 QF.factor 的证明，外层定理的 $B,c$ 是存在量词。[QC.refute_eight](QCRate.lean) 排除统一速率。 |
| 单一过程 | [QP.Series](QPSeries.lean) 规定每个正长度前缀方差为正。[QP.counterexample](QPCounter.lean) 保证全部前缀误差 $O_\beta(\sqrt n)$，指定子列恰好满足方差等式。该补稿的非高斯极限三阶矩为 $-w^3/135$，其中 $w$ 对应 Lean 的 QB.v。主文第 7.1 条采用另一构造。[QP.remark](QPCumulant.lean) 给出原信息三阶累积量沿端点除以维数的 $3/2$ 次幂的负极限。另见 [QP.refute_nine](QPRefute.lean) 和 [PL.LC.measurable](PLRegular.lean)。每个前缀精确取等的更强构造见主文定理 7.4。 |
