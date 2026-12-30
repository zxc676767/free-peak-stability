# 主文第 5 至 7 节的逐条核对

对照 [Manuscript.tex](Manuscript.tex) 与下列 Lean 定义和定理。名称省略共同前缀 `Planar.`。这里核对命题的含义和证明衔接，编译、公理审计和内核重放须另查本轮运行结果。

## 第 5、6 节

共同条件为 $n\ge1$、$1+ns>0$ 和 `ND.Law s f`。$D$ 的比较密度与输入密度峰值相同。第 6 节末另述的 $D_*$ 允许改变比较峰值，引自补充材料，不参与定理 6.1 的证明。

| 主文 | Lean 入口 | 核对结果 |
| --- | --- | --- |
| 引理 5.1 | [TD.paper_eq、paper_projection](TPPaper.lean) · [TD.crossing](TPCrossing.lean) · [TD.crossed](TPProjection.lean) | 归一化条件为 $MJ\,\mathrm{vol}(K)=1$，只需 $0\in K$。交点存在后，任给满足 $f(z)=M$ 的点都能以该点为顶点构造取到下确界的比较体。积分取正半轴，系数为 $1/2$。 |
| 定理 5.2 | [TS.maximum](TSBase.lean) · [TS.linear、linear_eq、attained、optimal](TSSharp.lean) · [TD.gauges](TPModel.lean) · [TL.lift_mix_iff](TLLifted.lean) · [TL.mixture_attained](TLMixtures.lean) | 最大值包含 $a=0$，不含右端点。$d=0$ 恰为规范函数密度。$d>0$ 必须选最大化参数，混合权重满足 $0<\theta\le1$，且 $n>1$ 时 $\theta=1$。半径的 $n$ 次幂混合等价于提升密度混合。纯模型和一维混合均能在任意给定正峰值实现。 |
| 定理 5.3 | [TS.asymptotic](TSAsymptotic.lean) · [JY.mean_cutoff](JYMeanLimit.lean) | 两个假设是 $s_n\to0$ 与 $n(1+ns_n)\to\infty$，后者已保证最终可容许。在均值处截断给出匹配下界。两项结论分别为 $\sigma C_{n,s}\to\sqrt{\pi/8}$ 与 $C_{n,s}\sim\sqrt{\pi(1+ns)/(8n)}$。 |
| 定理 6.1 | [V.coeff、peak](VBase.lean) · [V.stability、sharp_witness](VSharp.lean) · [V.optimal_power、no_little_o](VOptimal.lean) | $v=\sigma^2$ 恰为规范函数密度，允许原点在基体边界。$K=(B^2-W)/((n+1)J)$，$A=\max p_0$。指定或不指定输入峰值时，首项均为 $A K^{-1/(n+1)}\varepsilon^{1/(n+1)}$。任意充分小的正 $\varepsilon$ 均有方差亏损恰为 $\varepsilon$ 的见证。 |
| 引理 6.2 | [V.gap_pos、gap_continuous](VEquality.lean) · [V.flat_limit](VFResult.lean) | $e(c)$ 在闭半轴连续，对每个 $c>0$ 严格为正。$c\downarrow0$ 时，$d(c)/c$、$e(c)/c^{n+1}$、$D(c)/c$ 的极限依次为 $1,K,A$。 |
| 引理 6.3 | [BP.high_match](BPMatch.lean) · [V.comparison_all](VCResult.lean) | $0<d<\mu$ 保证唯一正匹配参数。Lean 证明 $\mathrm{TV}^3\le C d^2(e-e(c))$，常数先于输入和参数选取。取立方根并重命名常数即得正文，包括余量为零的情形。 |

## 第 7 节

这里 $s=0$，标准化须有 $v>0$。定理 7.3 的 $d=1-v/n$ 与第 5 节的均值亏损不同。过程的紧集对数凹性由 [PL.LC](PLInfinite.lean) 表述，[PL.LC.measurable](PLRegular.lean) 给出可测集版本，[JB.HasDensity](JBImage.lean) 要求像测度确有对数凹概率密度。

| 主文 | Lean 入口 | 核对结果 |
| --- | --- | --- |
| 定理 7.1 | [JB.threshold](JBThreshold.lean) · [JM.process_example](JMProcess.lean) · [JM.finite_iff、infinite_iff](JMThreshold.lean) | 上界含 $n^{-1/2}$ 和 $(1-v/n)^{1/3}$。每个 $0<\beta<1$ 在所有充分大维数都有精确方差 $\beta n$ 且距离一致为正的例子。过程先固定一个概率测度，每个正长度前缀方差为正，误差为 $O_\beta(\sqrt n)$，严格递增的块端点处误差为零且极限非高斯。 |
| 注记 7.2 | [JP.third_moments、not_small](JPConverge.lean) · [JP.skew](JPRatios.lean) · [JP.v'](JPScale.lean) | 块端点标准化三阶矩极限为 $-\sqrt{2/\pi}(4/\pi-1)/(r\beta)^{3/2}$，严格为负。原信息的三阶累积量不满足 $o(n^{3/2})$。对外部文献中假设的归属属于引文核查。 |
| 定理 7.3，输入与常数 | [Z8C.raw_transfer](Z8KRaw.lean) · [Z8B.score](Z8BScore.lean) · [Z8B.optimal_parameter](Z8BUnique.lean) · [Z8B.certified_optimum](Z8BOptimum.lean) | 取上半连续代表保留原信息方差、标准化分布函数和比值。$S$ 在整个正半轴有唯一最大点，位于 $(0,1/4)$，且 $0.53039086412<C_*<0.53039086413$。唯一性和数值围界分别核对。 |
| 定理 7.3，三个方差区间 | [Z8C.strict_kol](Z8CIff.lean) · [Z8C.checked_boxes、middle_bound](Z8KCertificate.lean) · [Z9.pair_data、gap](Z9Close.lean) · [Z9.raw_gap](Z9Raw.lean) | $0<v\le\sqrt n$ 时未加权距离已严格小于 $C_*$，分母至少为一。$v>\sqrt n$ 时，$v/n\le25/36$ 的区间由两棵覆盖树处理，$v/n\ge25/36$ 的区间由 Stein 恒等式处理。两端在分界点重叠，比值均至多为 $0.53$。 |
| 定理 7.3，高方差输入 | [Z9R.information_pair](Z9RPair.lean) · [Z9U.contraction](Z9UResult.lean) · [Z9G.bracket](Z9GMedian.lean) · [Z9T.singular](Z9TSingular.lean) · [Z9.actual_pair](Z9Tail.lean) · [Z8L.PairData](Z8LBridge.lean) | 秩分割保留底端原子，有限上端点之外的提升质量计入上半段。正向和反射方向均有测度配对。`Z9.pair_data` 从真实输入构造所需数据，最终定理无额外配对假设。协方差项由 [Z8E.Covariance.bound](Z8EEnd.lean) 另证同一估计。 |
| 定理 7.3，最优性与取等 | [Z9.optimum、raw_strict、realization](Z9Result.lean) · [Z9.raw_least、raw_ratios_eq、raw_dimensional](Z9Raw.lean) | $C_*$ 是共同系数的最小值。任何正方差有限维输入都不能取等。原密度和上半连续代表的逐维比值集合相同，逐维上确界趋于 $C_*$。构造定理给出方差最终为正，足以推出该极限，文中球壳例子的逐维严格正性另由内球和外壳的正质量得到。 |
| 定理 7.3，渐近取等 | [Z9.raw_iff](Z9Result.lean) · [Z9.extremal_formula、raw_strong_iff、raw_classification_full](Z9Raw.lean) · [Z8C.atom_free、Weak.small](Z8CWeak.lean) | 比值趋于 $C_*$ 当且仅当 $n_j\to\infty$ 且 $H_j\Rightarrow Z_{a_*}$。分布函数只在唯一原子之外要求收敛。弱收敛可替换为下分位数的均方收敛。$v_j\to0$ 是推论，不能单独替代此判据。 |
| 定理 7.3，双阶下界 | [Z7N.uniform](Z7NLower.lean) · [TG.K_eq](TGGaussian.lean) · [Z7N.no_smaller_dimension](Z7NResult.lean) · [Z7D.uniform_deficit](Z7DGap.lean) · [Z7D.no_sublinear_replacement](Z7DOptimal.lean) | $d=0$、$n\ge16$ 时下界为 $1/(1024\sqrt{2\pi n})$。正亏损下先固定统一维数门槛，再对每个 $0<d<d_0$ 精确实现 $v=n(1-d)$，下界为 $3ad-C/\sqrt n$。两项分别排除统一的小阶替换。 |
| 定理 7.4 | [Z7P.full_cert](Z7PRealize.lean) · [Z7N.weak](Z7NLimit.lean) · [Z7N.normalized_limit](Z7DLimit.lean) · [Z7N.exact_process](Z7NResult.lean) · [QP.Moments](QPBase.lean) | 同一块的形状参数同时校准所有前缀，线性协方差项和二次方差项分别抵消。拼接后同一过程的每个前缀方差都等于 $\beta n$。所有有限维连续线性满射的像都有对数凹密度。块端点子列的极限均值为零、方差为一、三阶矩严格为正，矩由极限律直接计算。 |
