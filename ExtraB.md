# 七篇补充稿的命题与 Lean 源码对照

本表人工核对七篇 TeX 中的 29 个编号定理、引理、命题和注记，检查相应 Lean 声明、主要定义、关键前提和结论的适用范围。名称省略共同前缀 `Planar.`。这里只对照源码，没有把编译成功当作文本与形式命题等价的证据，也未逐行复证正文中的每个计算。未找到同范围入口的地方明确标出。

## 两篇独立的分析论证

[HPCompact](HPCompact.tex) 与 [HPEquality](HPEquality.tex) 的摘要均已说明分析论证尚未完成形式验证。后者还明确依赖配套论文中的变分公式与几何引理。以下七项须分别理解。

| 稿件与编号 | 源码入口 | 核对范围与缺口 |
| --- | --- | --- |
| HPCompact 定理 1.1 | [LU.normal_compactness](OPDensity.lean) · [BDZ.extraction](BDZResult.lean) | 有实际密度的双高度紧性、移动法向上的极限和松弛能量预算。未找到原定理对所有高程局部一致的径向及支持函数两个极限、顶点正部估计与换用移动表面元的完整组合。 |
| HPCompact 引理 2.1 | [LU.trace_compactness](NJResult.lean) | 这里处理双高度输运位移的边界迹。未找到适用于任意支持函数差的去均值、去平移估计，以及文中一般光滑变分序列的强紧性证明。 |
| HPCompact 引理 3.1 | [HC.Inverse、dual_estimate、derivative、weak_dual](HCDual.lean) | 给定行列式、迹及混合积分条件后有二阶余量和配对极限。仍需把面积测度扰动体代入这些条件，并完成对整个 Hilbert 空间的延拓。 |
| HPCompact 引理 4.1 | [HC.identify](HCTwoLimits.lean) · [OP.factorization](OPFinal.lean) · [OR.sharp](ORResult.lean) | 前者假定配对极限等数据。后两者使用成对凸体、位移或对齐条件。未找到直接对任意光滑 $g_j$ 证明法向因子化和原文固定体松弛能量下半连续性的入口。 |
| HPEquality 定理 1.1 | [JD.Product.Fields.Inputs.test_iff、full_energy](JDGlobal.lean) · [JD.Extractible.sequence、all、budget_iff](JDSequence.lean) | 两项测试极限、能量取一及子列和预算判据在给定几何输入与归约时成立。序列版本要求可抽取性。针对一般实际输入，未找到消去这些前提的同一套极体测试证明。 |
| HPEquality 引理 2.1 | [JD.Product.Fields.Reduction](JDGlobal.lean) · [KY.profile_inputs](KYMain.lean) | 距离与 $rI_j/2$ 之差趋零写入归约的定义。几何输入构造另要求对偶上界与可实现函数的稠密性。未找到从本文密度假设直接导出 $I_j$ 有界及完整一阶归约的入口。 |
| HPEquality 命题 3.1 | [JD.Product.Fields.duality](JDGlobal.lean) · [积分定义](JDFormulas.lean) | 给定边界字段、连续参考函数及正尺度，对偶等式成立且上确界取到。平移约束、非负乘子、支持函数测试和 $\Psi_j/r$ 均在定义中。此命题本身无需假定距离归约。 |

**后续无条件结果。** 对 $n\ge2$、$1+ns>0$，[BEZ.global](BEZGlobal.lean) 证明无约束上下极限相同，[BEZ.sharp、classification、all_heights](BEZResult.lean) 给出系数与标记形状的变分刻画。[BEK.extremal_iff、extremal_all_iff、budget_iff](BEKResult.lean) 对实际密度给出子列、全抽取与预算判据，使用 [BEK.Frame](BEKBase.lean) 中的几何数据和比较距离余量。这些定理可独立引用，不能据此认定上述两篇的每个中间引理或原极体测试已形式化。

## 有限面、接触约束和恢复

| 稿件与编号 | 源码入口 | 核对结果 |
| --- | --- | --- |
| [Tents](Tents.tex) 定理 1.1 | [BDW.distance](BDWDistance.lean) · [BDW.cluster](BDWCluster.lean) · [BCQ.premium](BCQDual.lean) | 固定实现族对全比较类的距离比趋于 $V_{\partial}/(2v)$。严格增加须每个普通最优拟合均违反某个接触面约束。近最优参数只断言存在收敛子列。 |
| Tents 定理 3.1 | [BDP.least](BDPResult.lean) · [BDP.le_lower](BDPRates.lean) · [BDZ.positive](BDZPositive.lean) · [BDZ.family](BDZFamily.lean) | 多面体系数严格为正且不超过无约束下极限。最小常数覆盖零能量，精确预算族的输入定义见 [BDZ.Input](BDZActual.lean)。 |
| Tents 定理 4.1 | [BDZ.extraction](BDZResult.lean) · [BDN.Marked](BDNResult.lean) · [BDN.Coupled](BDNPair.lean) · [BDN.Matched](BDNMark.lean) | 文中在 $n\ge3$ 讨论，本入口覆盖 $n\ge2$。单位体积基体、能量收敛、平方误差趋零和两种接触指示量几乎处处最终一致属于同一抽取。 |
| [Cones](Cones.tex) 定理 1.1 | [BCW.distance、global](BCWDistance.lean) · [BCW.survival](BCWSurvival.lean) · [BCQ.premium](BCQDual.lean) | 对每个严格较小系数的最终下界等价于下极限估计。严格间隙先于实现族选定，小参数阈值可依赖实现族。推广至模量的除法要求 $Q>0$。 |
| Cones 定理 3.1 | [BCQ.ordinary、marked](BCQSolve.lean) · [BCQ.dual](BCQDual.lean) · [BCQ.unique](BCQUnique.lean) · [BCV.zero](BCVResult.lean) | 两种博弈均有鞍值。带接触约束时对偶最大值取到，正值时最优标量唯一，零值等价于消去全部正权残差。 |
| Cones 定理 4.1 | [BCQ.asymptotic](BCQAsymptotic.lean) | 固定最优对偶证书，斜率趋零和未饱和方向的残差趋零等价于费用趋优。源码表述为对全部测试参数的最终一致上界，下界由证书给出。未要求拟合参数有界。 |
| [Prisms](Prisms.tex) 定理 1.1 | [BBU.distance](BBUResult.lean) · [BBX.minima](BBXMinima.lean) · [BBR.rigidity](BBRResult.lean) | $n\ge2$ 时先取足够小的切角 $\varepsilon$，再任取 $\varepsilon<\eta<1$。普通值严格较低。近最优比较体的归一化漂移沿全序列趋于 $(1,p)$。 |
| Prisms 引理 2.1 | [BBW.Fit.full](BBWFit.lean) · [BBR.subsequence](BBRSub.lean) | 先选同一子列、同一极限参数对，再对所有 $-1<c<1$ 得到上界 $2VC$。 |
| Prisms 定理 5.1 | [BBI.minima、distance、recover](BBIExact.lean) · [BBI.drift](BBIDrift.lean) · [BBI.ceiling](BBIGap.lean) · [BBI.family](BBIResult.lean) | $n=3,s=0$ 时覆盖整个切角区间。两种拟合均唯一，归一化系数严格小于 $51/1000$。精确预算下与全局模量之差严格大于 $21\sqrt b/100$。 |

Tents 末尾说明 [BDZ.reduction](BDZResult.lean) 需要几何假设。后续的 [BER.tests](BERTests.lean) 与 [BEZ.aligned、global](BEZGlobal.lean) 已从对齐数据构造测试并证明全局结论。Cones 和 Prisms 结尾的待解事项也限定于各篇当时的证明范围。

## 两个截面与二维测试

| 稿件与编号 | 源码入口 | 核对结果 |
| --- | --- | --- |
| [Secant](Secant.tex) 定理 1.1 | [NA.local_bound、zero_case](NAZero.lean) | 同一常数控制所有比较律与取下确界后的误差，零亏损时精确。 |
| Secant 定理 2.1 | [NC.identity](NCIdentity.lean) · [NQ.slack_iff](NQResult.lean) · [NC.exact_energy](NCLimits.lean) · [NQ.near_cubic](NQCubic.lean) | 恒等式和逐点相等判据使用交叉条件，由 [JS.near_cross](JSSecant.lean) 在充分小正亏损下保证。能量余项和立方估计也在此范围。修订版首句明确沿用定理 1.1 的小亏损条件。零亏损另由剖面相等处理。 |
| Secant 定理 3.1 | [NK.mixed_insufficient](NKResult.lean) | 二维同峰、同精确亏损的两输入各层互为平移，混合面积测试相同，距离仍有严格的平方根量级间隙。 |
| Secant 定理 4.1 | [NC.sandwich](NCSandwich.lean) · [NC.endpoints](NCEndpoints.lean) · [NC.equality](NCResult.lean) · [NQ.extremal](NQEquality.lean) | 两个极限系数均保留。$n\ge2$ 的上极限取等须同时满足预算耗尽、被舍余量可忽略和重构比值趋优，重构距离为 $o(\varepsilon_j)$。 |
| Secant 定理 5.1 | [NS.finite_endpoints](NSResult.lean) · [NS.upper_iff、lower_iff](NSWitness.lean) | 有限平面问题保留两个系数。上界判据要求每个低能量列表有一个拟合，下界判据要求每个小预算存在一个对所有拟合有效的列表。 |
| Secant 定理 6.1 | [NI.polynomial](NIVolume.lean) · [NI.result](NIResult.lean) · [NN.identify](NNIdentify.lean) · [NN.arbitrary_origin](NNOrigin.lean) · [NI.Motion.Spectrum.exact](NIBudget.lean) | 固定严格可行且逐面有效的约束系统，展开按坐标雅可比识别系数。零能量核允许任意原点。正偏移实现须原点在体内或边界，反解精确预算须 $Q>0$。 |
| [Trapezoid](Trapezoid.tex) 定理 1.1 | [LU.scaled](LUWeighted.lean) · [LW.equal_iff、one_implies_all](LWClassify.lean) · [LW.sharp](LWSharp.lean) | 同一个平移适用于所有权重。内点取等当且仅当平移位似。盒子给出二次幂和端点线性阶的最优性。正文明确数值上界只在叙述中给出，Lean 保证常数存在。 |
| Trapezoid 注记 1.2 | [LU.required](LUNecessary.lean) · [LW.sharp](LWSharp.lean) | 体积版直接给出 $K_n\ge8n$。半径版同一下界也可由 $n(r-1)\le r^n-1$ 对单位体积中点应用体积版推出。 |
| Trapezoid 定理 2.1 | [LU.global_dist、global_modulus、sqrt_order](LUResult.lean) | 所有正维数有全局平方根上界，匹配下界限于 $n\ge2$。 |
| Trapezoid 定理 3.1 | [LB.QData.trapezoid](LCResult.lean) · [LX.planar](LXResult.lean) | 每个内点参数均有达到精确小预算的梯形族，优化后得到文中下界。这里单独证明的是下界。 |
| Trapezoid 定理 4.1 | [LX.criterion](LXCriterion.lean) · [LX.planar](LXResult.lean) | 在选定抽取上，取等要求最优标量、面积饱和和对每个允许加数的定向收敛。 |
| Trapezoid 定理 4.2 | [LX.moving_iff](MHEquality.lean) · [LX.multiplier_iff](MHResult.lean) · [LX.SmallPart](MHData.lean) | 移动测试沿原序列成立，方向误差须对 $0\le R\le4$ 的所有允许加数一致趋零，亦有表面乘子版本。 |
| Trapezoid 引理 5.1 | [LY.construct](LYResult.lean) · [LY.variation](LYVariation.lean) | 在共同有界、逐径向迹极限、凹性及小扰动条件下构造凸体，径向差商按球面测度在 $L^1$ 中收敛。 |

Secant 和 Trapezoid 结尾均说明各自测试的适用边界。二维自由峰值的后续完整取等判据见 [PW.all_laws](PWResult.lean)，高维无约束结论见上列 BEZ、BEK 入口。
