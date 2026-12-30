# 第 1 至 4 节的正文与 Lean 对照

逐项核对 [主文源码](Manuscript.tex) 的 11 个编号结果与相关定义、定理类型和证明。以下省略命名空间 `Planar`。各项主要数学结论均有对应证明。此表说明如何从形式陈述读出论文结论，编译与内核重放另见工程记录。

在密度问题中，[ND.Law](NDLaw.lean) 要求非负、可积、总质量一及上半连续性。正集上的凹凸性按 $s$ 的符号分三种。$n>0$ 时，$1+ns>0$ 等价于稿件的 $s>-1/n$。[信息量](CenterDensity.lean) 采用 $\log(M/f)$，零密度集不影响抽样律。层集以对数高度 $y$ 参数化时，剖面中的自变量为 $t=T(y)$。

| 编号 | 已核对的范围和边界 | Lean 入口 |
|---|---|---|
| 定理 1.1 | 峰高可任意预先指定为正数。内部的两条参数方程各有唯一正根，方差范围为整个闭区间。$m=0,n$ 时方差集分别为 $\{0\},\{n\}$。一维上端为 $2m-m^2$。 | [JI.log_region、interval_one](JIRegion.lean) · [HD.parameters](HDParameters.lean) |
| 定理 1.2 | 比较密度和原密度峰高相同。[TD.paper_eq、paper_log](TPPaper.lean) 把代码中的均值取等类与正文的规范函数类对应起来。最优线性系数取 $n\to\infty$，局部方差模量固定 $n$，取 $\varepsilon\downarrow0$，幂次为 $1/(n+1)$。 | [JI.stability、linear_best](JIStability.lean) · [V.sharp_log](VLog.lean) |
| 引理 2.1 | 验证正层半径的单调性与凹性、提升密度、均值及方差各增加一。逆构造同时给出指定峰高、同心闭球层与零层交集。 | [BP.radius_profile、pR_density、lifted_stats、realize_pR](BPProfile.lean) |
| 引理 3.1 | 符号条件及加权尾部单调版本只需几乎处处成立。形式命题允许两分隔点相等。原律和提升律对每个期望有限的严格凸检验取等，当且仅当提升密度差几乎处处为零。 | [BL.remove_ae](BLVersion.lean) · [BL.Sharp](BLRemove.lean) |
| 定理 3.2 | 固定 $0<m<\mu$，截断和平顶参数各自唯一。原律、提升律及方差采用相同的端点剖面取等条件。固定峰高下，中间方差均可实现。 | [BP.low_unique、high_unique](BPMatch.lean) · [BL.extremal、boundaries](BLExtremal.lean) · [BL.complete_equality](BLEquality.lean) |
| 注记 3.3 | 正层仿射段上的位似和相对于固定参考体的平移向量分开处理。向量在 $t=T(y)$ 上仿射。常半径段由嵌套和同体积确定。零层由交集延拓，可退化为单点。 | [PR.AffineRange.pair](PRAffine.lean) · [PR.AffineRange.model](PRFamily.lean) · [PR.AffineRange.moving](PRMoving.lean) · [PR.Model.peak、upper_geometric_iff](PRPeakLevel.lean) · [BL.low_geometric_iff](BLEquality.lean) |
| 定理 3.4 | 参考变量为独立均匀变量的负对数各自除以相应速率后的和。两条中心凸序及严格性均覆盖原变量与提升变量。$d>0$ 时方差亏损依次控制原变量与提升变量的下侧二次余量，后一项严格为正。 | [Center.W、mu](CenterModelLaw.lean) · [ND.Law.centered、variance](CenteredInformation.lean) |
| 推论 3.5 | 固定 $0<\theta<1$，下端极限为 $(\theta/(1-\theta))^2$，上端亏损 $n-v_+(n)$ 从正侧趋零，它与 [HD.leading](HDHighLimit.lean) 之比趋于一。距离趋一适用于任意满足所给均值的序列。由上端序列排除与维数无关的模函数。 | [BL.separation_laws](BLLimits.lean) · [BL.paper_limit、paper_no_modulus](BLPaperD.lean) |
| 定理 4.1 | [MT.System 和 Spline](MTBase.lean) 覆盖有限或无穷上端、正连续权、各初段零点数和加权可积性。内结点计两次，正截距与正尾斜率各计一次。端点判据为指数至多 $k$，单点判据为指数小于 $k$。非退化时两端斜率类型相反，更换最后检验只可能交换两端。唯一性指在开区间上逐点相等。 | [MT.constrained](MTConstrained.lean) · [MT.extremal_iff、singleton_iff、moment_range](MTRange.lean) · [MT.spline_unique](MTCompare.lean) |
| 注记 4.2 | $n=1$ 的归一化剖面对应紧区间上的概率矩问题。代码用 $a/(1+a)$ 紧化。两端延拓分别为导数之比和积分之比。变换后每一初段仍满足零点计数。 | [MT.linear_probability、linear_reduction](MKLinear.lean) · [MT.dual_endpoints、transformed_chebyshev](MKCheb.lean) |
| 推论 4.3 | 已给 $\ell$ 个互异阶，额外一阶也互异，均大于 $\max(0,-ns)$。一阶使用 Shannon 熵。代码中的 $k=\ell$，剖面指数上限为 $k+1$。零尾斜率端与不同剖面的熵差乘 $\prod_i(q_i-q)$ 严格为正。取等确定剖面与信息律，未要求原空间密度唯一。 | [MT.renyi](MTRenyi.lean) · [MT.entropy_extremal_iff](MTEnds.lean) · [MT.entropy_law](MTSame.lean) · [MT.entropy_sign](MTEntropy.lean) |

## 证明路线和数值插图

定理 4.1 的纸面证明构造局部一致逼近的严格凹保矩剖面。Lean 通过 [MT.regularity](MTBoundary.lean) 和 [MT.interior_or_low](MTSlice.lean) 得到同矩的严格凹剖面及可行值集内点，配合边界样条判据排除空隙。[MT.Adm.represent](MTRepresent.lean) 用右导数的分层积分表示剖面。此处核对的是定理结论，纸面证明中较强的近似陈述未列为独立形式化成果。

图 1 的四条折线共 344 个内部节点。以 53 位十进制运算对参数方程分别二分求根，代回方差公式，归一化纵坐标与图中值的最大绝对偏差小于 $5\times10^{-7}$。例如 $n=4,m=2$ 的方差端点约为 $0.32510915$ 与 $3.42114303$。此项是插图数值复算，区间定理由 Lean 的精确公式支持。
