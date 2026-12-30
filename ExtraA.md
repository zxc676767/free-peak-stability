# 六篇自由峰值补稿与 Lean 源码的逐项对照

按各篇自身编号，手工读取六份 TeX 的 29 个编号结果（含一条注记），对照下列 Lean 定义、定理类型和相关证明步骤。条目中的命名空间省略 `Planar`。**对应**指检查到所列结论或可直接合用的证明。**部分**指出附加条件或未核对到的部分。**异证**指另有达到相关目标的定理，不能据此认证该条原有的中间命题。**未定位**只表示本次未找到同一陈述。这里不作逐行证明翻译，不以历史日志判断通过，也不把其他变分公式自动视为等价。

[FP.dist 和 FP.modulus](FPBase.lean) 从 `ND.Law` 中对达到参考均值的比较律取总变差下确界，再对亏损不超过预算的输入取上确界。峰高可变。比较类的几何识别见 [FL.zero_iff_gauge](FLZero.lean) 及 [TD.paper_eq](TPPaper.lean)。[JI.affine](JIInvariant.lean) 与 [OK.affine_dist](OKAffine.lean) 分别给出峰高的雅可比变换、方差及自由距离不变性。固定正峰高的推论可用标量伸缩取得。

## [FreePeak](FreePeak.tex)

| 编号 | 结论与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | **对应**。一维 $s>-1$，极限为 $(1+s)/2$。允许峰高集合只须含正数，固定峰高的构造可精确花完每个充分小的预算，排除大于一的幂。 | [FS.sharp、free_peak、best_constant](FSSharp.lean) · [FS.optimal_power](FSOptimal.lean) |
| 命题 2.1 | **对应**。任意正维数，两侧不等式及零距离的逐点刻画成立。下确界约束是同峰距离恰为 $u$。除以 $u^{n+1}$ 的极限为 $1/((n+1)JA^{n+1})$。 | [FL.free_lower、zero_iff_gauge](FLZero.lean) · [FP.bounds](FPBase.lean) · [FS.zero_free](FSEnvelope.lean) · [FL.trade](FLTradeLower.lean) · [FL.tradeoff](FLTrade.lean) |
| 引理 4.1 | **对应**。代码中绝对值积分和上界均带因子 $1/2$。取等当且仅当折点为零。远离零的一致严格余量与 $b<1/2$ 的近端积分分别验证。 | [FSH.hinge、hinge_eq_iff](FSHHinge.lean) · [FS.uniform_gap](FSUniform.lean) · [FS.near_early](FSLow.lean) |
| 定理 6.1 | **对应**。两侧的斜率参数积分之和 `tailCost` 对应 $Q_\eta$，含端点 $\ell=\eta$。预算版本允许零亏损，并另需亏损与预算之比趋一。 | [FS.chart、FS.Chart.tailCost](FSChart.lean) · [FS.equality_iff](FSEquality.lean) · [FS.envelope_iff](FSEnvelope.lean) |

## [FreeGeometry](FreeGeometry.tex)

二维的 [LB.QData](LDQuantile.lean) 使用均值为一的 $rX$ 与 $2UrX$。[FG.QuantileData](FGQuantileStrict.lean) 记录的是 $B_Z(c)-c$。故 `PZ.planar` 中的 $B(-c),L(-c)$ 分别对应稿件的 $c-A(c),c-A_*(c)$，外部因子为 $r=(1+2s)/2$。

| 编号 | 结论与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | **部分**。所有 $n\ge2$ 的平方根阶、严格正且有限的极限和零距离判据有证。未定位该处含 $Q$ 和 $\lfloor n/2\rfloor$ 的显式箱体下界的完整陈述。 | [LU.sqrt_order](LUResult.lean) · [BEZ.sharp](BEZResult.lean) · [FL.zero_iff_gauge](FLZero.lean) |
| 定理 1.2 | **对应**。二维真实总变差模量的极限等于所给标量最优值，梯形族可达相同首项。 | [PZ.planar、match_all](PZLimit.lean) · [XW.attain](XWResult.lean) |
| 命题 1.3 | **部分**。内点唯一最大值与二维最优点处两项相等有证。未定位文中逐项导数公式及三种一阶判别的合并等价式。 | [FG.unique_maximizer](FGUnique.lean) · [XW.unique、binding](XWResult.lean) |
| 引理 2.1 | **对应**。割线恒等式中平方修正为 $Zd_\ell^2-d^2$。加权积分、质量差、截距的 $n+1$ 次方及紧集一致误差分别有界。代码使用对数高度及含峰高的归一化。 | [JS.secant_identity、sharp](JSSharp.lean) · [JS.near_bound](JSSecant.lean) · [JS.near_radius](JSLocal.lean) · [JS.budget](JSBudget.lean) |
| 引理 3.1 | **对应**。定量中点估计给出同一平移，逐层对称差与添入原点后的体积代价分别估计。 | [LU.midpoint](LUResult.lean) · [JS.near_discrepancy](JSUpper.lean) · [HG.rough](HGRough.lean) · [HG.correct_origin](HGCorrected.lean) |
| 引理 4.1 | **部分**。层体积具指定多项式时，峰高和亏损的二、三阶余项均有证。一般几何构造 `BAV.realizes` 要求 $P$ 正体积，稿件还允许低维 $P$。 | [FG.asymptotic](FGAsymptotic.lean) · [BAV.realizes、marked_laws](BAVLaw.lean) |
| 引理 4.2 | **异证**。已定位多面体比较的子列提取与下界。`BCW.cluster` 对距离系数附加上界，且要求 $P$ 正体积。未定位对任意 $O(\gamma)$ 比较列都产生给定总质量的有符号边界测度的命题。 | [BCW.cluster](BCWCluster.lean) · [BCW.distance](BCWDistance.lean) |
| 引理 5.1 | **异证**。两参考高度的紧性、混合面积响应和能量控制有对应步骤。未定位稿件所述所有紧时间区间上整圆的一致收敛与逐时 $H^1$ 弱收敛的合并命题。 | [OD.flat_extract](ODFrame.lean) · [OC.Limit](OCView.lean) · [OC.energy](OCEnergy.lean) |
| 引理 6.1 | **异证**。由可行试探方向构造真实比较律并得统一上界。此路线用 `PE.scores` 和 `FlatMid`，未逐项证明与文中 $\mathcal I(U)$ 及原提取条件等价。 | [OD.fitted](ODResult.lean) · [PE.scores](PEBest.lean) · [PZ.fitted_bound、sequential](PZSharp.lean) |
| 定理 9.1 | **部分**。对具指定面数据的 $K$ 和正体积紧凸 $P$，距离首项、对偶最大值和正能量时的全局下界有证。任意降维 $P$ 仍须另作衔接。 | [BDW.distance](BDWDistance.lean) · [BCQ.dual](BCQDual.lean) · [BCW.global](BCWDistance.lean) |
| 命题 9.2 | **部分**。二维交点处取最优及梯形实现有证。未定位所有维数中 $Q_n^+>Q$、负最优点分支判别和取 $\lfloor n/2\rfloor$ 个乘积因子的下界的整套证明。 | [XW.binding、attain](XWResult.lean) · [FG.unique_maximizer](FGUnique.lean) |

定理 9.1 的符号换算值得单列。[BCL.Certificate](BCLBase.lean) 的标量取 $-c$，面系数取 $r(\alpha_i-c)$。由 [YH.price](YHResult.lean) 的符号积分及 [ICZ.priceStar](ICZBase.lean) 的降维变换，普通和零支撑面的下端分别改用两种价格。两条平衡条件使中心化前后的目标相同，端点 $c=\pm1$ 只贡献零。这里是手工换算。[PR.Solid](PRSolid.lean) 要求正体积，直接调用一般构造时须检查这一点。

## [EqualityPlane](EqualityPlane.tex)

| 编号 | 结论与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | **异证**。已有所有输入的双层能量判据及极值子列的梯形必要条件。未核对到以锚定长度比例 $\Gamma_F$、面测度与辅助凸集 $P$ 表述的同一充要条件。 | [PW.all_laws](PWResult.lean) · [XW.extremal_limit](XWResult.lean) · [PZ.fitted_iff](PZEquality.lean) |
| 引理 3.1 | **部分**。可行拟合值饱和有相关证明。未找到增加正折线及负指示函数之后仍有 $I^+=I$ 的原命题。 | [PW.fitted_optimizers](PWResult.lean) · [PZ.saturated](PZEquality.lean) |
| 注记 4.1 | **部分**。预算饱和条件及比值换元有证，趋一保证最终亏损为正。其余条件若采用上文的锚定判据，仍依赖定理 1.1 的衔接。 | [NC.rescale](NCBudget.lean) · [PW.all_laws](PWResult.lean) |

## [PlanarStability](PlanarStability.tex)

| 编号 | 结论与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | **对应**。小预算下使用最大可行根，固定正峰高可达，全部非负高度的同峰取等几何有证。$n\ge2$ 的自由距离比值估计对全部同峰最大者一致。 | [JS.exact_common](JSExact.lean) · [JS.exact_geometry](JSGeometry.lean) · [JS.decoupling](JSDecouple.lean) |
| 定理 2.1 | **对应**。面积一、允许平移。`KT.transfer` 证明中具体选取 $10200$，并处理零亏损及至少 $1/16$ 的情形。导出类型 `JS.QuantitativeBM 2` 只写存在常数。密度估计另有依赖 $s$ 的常数。 | [KD.small、density_bound、planar_order](KDSmall.lean) · [KT.transfer](KTTransfer.lean) · [JS.QuantitativeBM](JSUpper.lean) |
| 定理 3.1 | **对应**。$n=3,s=0$ 对所有比较律取下确界后仍有六面体下界。$0.261356376402204977$ 与其后一个 $10^{-18}$ 网格点夹住测试值，仅下端给全局下界。 | [JW.Patch.three_exact_lower](KMGlobal.lean) · [test_sq、test_interval、certified_liminf](KMPrecision.lean) |

## [HigherPeak](HigherPeak.tex)

| 编号 | 结论与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | **部分**。`BEZ.sharp` 对 $n=m+2$ 无条件证明真实极限存在、正且有限，并与上下界相等。`BEJ.rates` 用两个正体积多面体和标记点。未定位把该值识别为原文棱角矩阵式 (1.3) 并限制为有理顶点的完整证明。 | [BEZ.sharp](BEZResult.lean) · [BEJ.rates、supremum](BEJResult.lean) · [BEJ.Sample](BEJSample.lean) · [BEY.Sample](BEYBase.lean) |
| 引理 3.1 | **部分**。有局部测试向多面体上确界转移的估计。未定位对任意 $L^2(S_K)$ 有限松弛能量函数、保留零支撑分层的有理多面体逼近。`BEJ.approximate` 给多面体逼近，未要求顶点有理。 | [BEY.local_price](BEYLocal.lean) · [BEJ.approximate](BEJApprox.lean) |
| 引理 4.1 | **异证**。已定位规范比较律、径向变化和符合拟合目标的提取。未定位对原文每个允许的 $b$ 都实现所写径向 $L^1$ 极限的陈述。 | [BAQ.trial](BAQGauge.lean) · [BAQ.fit_strong](BAQStrong.lean) · [BAG.extraction](BAGUpper.lean) |
| 定理 5.1 | **异证**。子列再提取、首项达到最优及预算版的充要条件已有证明。形式条件使用 `Frame`、`Spent` 和比较律损失。尚未核对到原文以 $\lambda_j,d_j,\Psi_j$ 为证书的等价转换。 | [BEK.extremal_iff、budget_iff](BEKResult.lean) · [BEZ.classification、all_heights](BEZResult.lean) |
| 命题 6.1 | **对应**。三维对数凹六面体下界严格超过 $0.261356$。乘积表达式用 $\min(F,G)\le F$ 放宽，$F$ 的伽马阈值形式由 `mass3` 表示，放宽后仍小于 $0.259$。此比较无需一般乘积下界的几何证明。 | [Warp.example_three](HWExample.lean) · [Warp.product_ceiling](HWResult.lean) · [JW.Patch.beats_products](KMPrecision.lean) |

## [HPBounds](HPBounds.tex)

| 编号 | 结论与范围 | 相关源码及缺口 |
|---|---|---|
| 定理 3.1 | **未定位**。有多面体面积扰动和收敛估计，未找到文中闭约束最大值 $F(\tau_N)$、显式 $U_N$ 及其收敛到 $H$ 的联合定理。 | [BEH.perturb](BEHResult.lean) · [BEI.perturb](BEIResult.lean) |
| 命题 3.2 | **未定位**。未找到 $\xi<1$ 下所列误差常数及对 $s$ 一致的 $O_n(N^{-1}+2^{-3N/(2n)})$ 界。 | [BEH.Bounds](BEHScalar.lean) 控制面积扰动中的标量参数，未覆盖该误差率。 |
| 定理 4.1 | **未定位**。可计算参数、有效网格、有效误差上界及上下搜索终止性均需单独论证。从数学上的上确界表示不能直接推出可计算性。 | [BEJ.supremum](BEJResult.lean) 给出变分值，未提供按精度输出有理包围区间的程序或终止证明。 |

上述范围差异不构成对相应纸面论断的反例。引用形式化结果时，可直接引用二维 [PZ.planar](PZLimit.lean) 和任意 $n\ge2$ 的 [BEZ.sharp](BEZResult.lean)，同时注明各自所用的常数定义。
