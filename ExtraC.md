# 合订本第 12 至 17 篇及第 21 篇的逐项对照

按各篇自身的节号和编号，手工比对七份 TeX 的 50 个编号条目与 Lean 源文件中的相关定义、假设、量词、结论及关键证明步骤。下表省略命名空间 `Planar`。链接指向主要入口，个别结论分布在若干引理或证明内部。表中明确区分了后续补证、纸笔推导和数值复算。本表不把逐句翻译、历史叙述或引文归属计作内核验证。

多维条目共同使用 $1+ns>0$。许多模块取 $n=m+2$。总变差含因子 $1/2$，集合对称差体积用全量。应区分两类假设。[对齐条件](OPAligned.lean)要求中点法向读数的强收敛及两项二阶控制。[联合恢复](ORRecovery.lean)要求对任意移动的内部插值参数都得到指定的迹与能量。第 14、15 篇针对恢复序列的精确距离不能直接套到任意输入。

## 第 12 篇 [Normals](Normals.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 2.1 | 梯形族允许仿射像。规范化后要求边长比趋近 $I_s$、横向顶点偏移为 $o(\delta_j)$，纵向仅受可行性约束。预算版本另要求用尽预算。第 14 篇证明区间退化为单点。 | [OK.trap_limit](OKTrapBest.lean) · [PZ.trapezoid_iff](PZResult.lean) · [XW.singleton](XWSingle.lean) |
| 命题 3.1 | 平面公共仿射坐标中，支撑差扣除平移后在紧集上一致收敛。内部原点可变，法向迹几乎处处识别。 | [OA.planar](OAResult.lean) |
| 定理 3.2 | 接触约束作用于全部协向量。拟合保留峰高归一化，重构层误差在正高度紧集上一致收敛。 | [OD.fitted](ODResult.lean) · [OD.Samples.uniform](ODUniform.lean) |
| 命题 3.3 | 原篇第 3 节与文末把全高度夹逼列为纸笔步骤。第 13 篇命题 2.1 证明末说明已补齐。后续代码先给出除单个截断高度外的统一可积控制，再处理非正高度与重构误差。对固定拟合取极限后才取下确界。 | [PA.fitted](PAResult.lean) · [PB.cap_limit](PBResult.lean) · [PD.full_price](PDFull.lean) · [PD.fitted、extract](PDResult.lean) |
| 定理 4.1 | 一个子列适用于所有内部坐标原点。法向分量通过法向映射因子化，因子可随原点变动。 | [LU.aligned_compactness](OPComplete.lean) · [OP.factorization](OPFinal.lean) · [OS.sequence](OSSequence.lean) |
| 定理 5.1 | 体积超额的尺度为 $(2\delta_j)^2$，下界含 $n(n-1)t(1-t)/2$。可预给任意趋零正步长，恢复多面体对共用于每个固定 $0<t<1$。 | [OR.attain](ORAttain.lean) · [OR.aligned_matching](ORFinal.lean) |
| 定理 6.1 | 原高度权重给出 $IE\le1$ 及余量极限。等号条件含偏移项趋零，下一节进一步排除等号。 | [OS.sequence](OSSequence.lean) · [OP.all_bills](OPAll.lean) |
| 定理 7.1 | 改进权重积分为 $4/\ell^2$。饱和须同时满足高度开支的 $L^1$ 收敛和偏移项趋零，旧界严格。 | [OT.sharp_integral](OTSharp.lean) · [OT.weaker](OTStrict.lean) · [OW.sequence](OWSequence.lean) |
| 定理 8.1 | 给定插值体 $Z$ 含零，构造真实密度及含零高度的层集。仅推导二阶能量时，正高度体积相同即可。 | [OU.density_realization](OUAll.lean) · [OU.layer_energy](OUQuadratic.lean) |
| 定理 8.2 | 任给 $0<\eta_j<1$ 趋零及正上限，选取更小的 $\tau_j$。能量与密度亏损趋同，法向读数允许移动高度和插值点。 | [OX.joint](OXJoint.lean) · [OX.readout](OXRead.lean) |

## 第 13 篇 [Height](Height.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | $s>-1/2$ 时二维自由峰值、双截面、有限平面优化和移动梯形四种模量有同一严格正首项。 | [PZ.planar、match_all](PZLimit.lean) |
| 命题 2.1 | 同一输入子列适用于每个固定拟合。位置无关版先给出全高度距离极限，位置相关版允许连续且对位置凹的扰动，保留接触条件。 | [PD.Achieved、trial](PDTrial.lean) · [PE.Allowed、Trials、extract](PEBest.lean) |
| 引理 3.1 | $-1<c<1$。条件均值的普通下界用于非接触处，接触处用另一价格。平移和高度矩均消失。 | [PT.support_bounds](PTSupport.lean) · [PU.lower](PUResult.lean) · [PK.Polar.translation](PKMoments.lean) · [PM.preserve](PMResult.lean) |
| 定理 5.1 | 两体各自的法向读数均须在 $L^2$ 收敛。极限为最优仿射残差，最小值可取，严格正恰对应迹非仿射。 | [QC.Motion](QCMotion.lean) · [Motion.optimum、compact](QCOpt.lean) · [Motion.positive](QCResult.lean) |
| 定理 6.1 | 任取严格低于阈值的正数 $b$，最终对比较律的下确界有下界，因而同时控制全部比较律。除以亏损平方根时另用正能量极限。 | [QE.lower](QEResult.lean) · [QE.normalized_lower](QENormalized.lean) · [PC.joint_distance](PCConclusion.lean) |
| 定理 6.2 | 从非仿射对齐迹得到所有小预算下的严格正下极限估计，无需预设恢复序列恰好命中每个预算。 | [QE.all_budgets、modulus_lower](QEFloor.lean) |

## 第 14 篇 [Median](Median.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | $p^2=kg$，唯一边长比 $p/k>1$。在第 13 篇的规范化提取下，极限为梯形，标记可取短边端点或内部任一点。符合条件的单位面积剖面均能由密度实现。 | [XW.crossing](XWSingle.lean) · [XW.shape_of_saturation、eligible_iff、attain](XWResult.lean) |
| 引理 2.1 | 在单独最大化普通价格的参数处，辅助上界与切线估计共同推出 $k_0g_0\le p_0^2$。 | [XW.upper](XWCap.lean) · [XW.tangent](XWTangent.lean) · [XZ.bound](XZResult.lean) · [XY.algebra](XYAlgebra.lean) |
| 定理 4.1 | 一般恢复律给出中位数下界。另对非仿射对齐迹给出全预算下极限。前者由对每个严格较小的常数最终成立读出。 | [XT.spread_formula](XTSpread.lean) · [XU.lower](XUIntegrated.lean) · [XV.modulus_lower](XVGlobal.lean) |
| 定理 5.1 | 对指定比较序列，达到中位数下界等价于整条实轴上的损失函数 $L^1$ 收敛。对下确界，量词改为存在这样的序列。 | [XT.recovery_iff](XTApplication.lean) · [XT.distance_iff](XTDistance.lean) |
| 定理 6.1 | 中心化及正能量极限推出所需的峰值尺度控制。零截距最优时上下界匹配，当凸体关于零对称且迹函数为奇函数时该条件成立，允许预给步长及上限。 | [ZW.automatic、sharp](ZWResult.lean) · [ZV.upper](ZVResult.lean) · [ZT.symmetry](ZTSymmetry.lean) · [ZV.realize](ZVDiagonal.lean) |
| 定理 7.1 | 中心化下零截距是必要条件。若不存在则最终保持严格间隙。反向充分性另用正能量极限。 | [ZZ.necessary、distance_iff](ZZResult.lean) · [ZZ.strict_gap](ZZGap.lean) |

## 第 15 篇 [Joint](Joint.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | 内部标记的联合恢复及匹配的正能量下，以 $d_j$ 和亏损平方根归一化的系数分别为 $\mathcal J/(2V)$、$\mathcal J/(2V\sqrt E)$。严格改进的零截距判据另需中心化。 | [YM.exact_distance、strict_iff](YMResult.lean) · [YG.normalized_exact](YGFinal.lean) · [YJ.exact_min、gap_iff](YJResult.lean) |
| 引理 2.1 | 固定残差和满足平衡式的参数，约束为可积且零均值。最优剖面在几乎处处意义下唯一。两质量和为正才断言平衡参数唯一。 | [YJ.dual](YJAngle.lean) · [YJ.realize、optimal_iff](YJPrimal.lean) |
| 引理 3.1 | $O(d_j)$ 距离给出子列、平移及截距的极限。以唯一满足 $S(t)=q$ 的高度为锚，面积差有界，径向幂差在每个固定正高度收敛。 | [YL.extract](YLResult.lean) · [YR.variable_diff](YRVariable.lean) · [YN.recenter](YNChart.lean) |
| 命题 3.2 | 有符号积分控制修正项均值，无符号积分给出真实总变差。正文的 $o(1)$ 展开在桥接证明内部作为局部结论成立，导出声明给出均值极限与两种距离极限的等价。 | [YN.read](YNRead.lean) · [YN.bridge](YNTransfer.lean) · [YQ.negative](YQResult.lean) |
| 定理 4.1 | 每个子列可再提取，且极限空间参数最优、径向修正以 $L^1$ 趋近唯一剖面。与定理 1.1 合并即得相对下确界的超额为 $o(d_j)$。 | [YN.equality](YNResult.lean) · [YN.classification](YNClass.lean) |
| 定理 5.1 | 截距唯一。允许多个平移，其刻画为同一截距下绝对残差积分相同。形式入口使用双体运动假设，本文恢复条件提供该假设。 | [YO.intercept、all_minimizers](YOResult.lean) · [YO.equal_masses](YOScalar.lean) |

## 第 16 篇 [Boundary](Boundary.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 引理 2.1 | 在接触集上，法向与径向参数的联合测度分解为直积，包含接触零测度情形。接触外规范函数几乎处处为一。 | [IBF.joint](IBFJoint.lean) · [IBF.xi_off](IBFGauge.lean) |
| 引理 2.2 | 降维用 $n-1$ 和 $s/(1+s)$。等式对任意实系数成立，源码以平移后的绝对损失函数表示。 | [ICZ.star_law](ICZLaw.lean) · [ICZ.fee_star](ICZFee.lean) |
| 定理 2.3 | 区分非负残差、非接触负残差和接触负残差。最后一类使用严格较高的价格，等号确定两项修正。 | [IDB.positive](IDBEqual.lean) · [IDB.negative](IDBOpt.lean) · [IDE.premium](IDEOpt.lean) · [IBH.optimum](IBHResult.lean) |
| 定理 3.1 | 在文首法向因子化和运动假设下，外层最小值达到。三质量全零时修正为零，平衡参数可以任取。代码把 $\rho^n$ 并入残差。 | [IGM.attained](IGMMin.lean) · [IGM.classification、realize](IGMResult.lean) · [ICY.weighted_trial](ICYWeight.lean) |
| 定理 3.2 | 附加价与接触负质量 $Z$ 成双侧线性比较。重新拟合后取等仅要求存在一个无负接触的未标记最优解。序列判据允许近似最优解。 | [IDE.uniform](IDEUniform.lean) · [IGM.premium](IGMPeak.lean) · [IGM.vanish_peak](IGMVanish.lean) |
| 注记 3.3 | 说明定理 3.2 的存在量词。单个拟合有严格附加价，不能据此断定重新拟合后仍有严格间隙。下方给出手算例。 | [IGM.premium](IGMPeak.lean) |
| 定理 3.4 | 标记代价上半连续且有极点最大化。接触集几乎处处包含时满足单调性，取等由新增负质量为零的最优拟合刻画。 | [IGM.upper、worst](IGMMax.lean) · [IGM.compare](IGMCompare.lean) |
| 命题 3.5 | 严格凸体没有正测度接触，允许边界不光滑。 | [IGM.no_contact、strict_convex](IMStrict.lean) |
| 定理 4.1 | 固定内部坐标后允许再取子列。先固定最优三元组，再针对任意 $a\ge0$ 构造实际凸体，径向幂和体积两个极限均包含在实现条件中。 | [IGH.near_input](IKResult.lean) · [IGH.Centered、Realized](IKRealized.lean) |
| 命题 5.1 | $n\ge3$，小切角下有限模型的最优参数唯一，切面标记带来严格增加。Lean 从离散权重及支配条件出发。原文将切角几何到各面权重的计算列为纸笔推导。 | [IP.cuts、example_packet](IPCube.lean) · [IP.unique_fit、strict_price](IPResult.lean) |
| 注记 5.2 | 三维 $s=0$、切角 $1/16$ 的间隙除以 $d$ 位于 $(0.000176980405224,0.000176980405225)$。这是独立有理数界。 | [CheckBoundary.py](CheckBoundary.py) |

注记 3.3 的手算例取 $K=[-1,1]^2$，标记 $(1,0)$。竖边迹为 $-1$，横边迹为 $1$，可用半边长 $1-d,1+d$ 的矩形与原正方形作比较。每条边的径向权重为 2。未标记时由两对相对边的三角不等式，总绝对残差至少为 8。取零截距，平移为 $(0,0)$ 或 $(-1,0)$ 时正负质量均为 4，平衡参数为零，故两者都达到未标记下界。右边的负质量分别为 2 和 0。这个例子只解释量词，未作为独立 Lean 定理列出。

## 第 17 篇 [Levels](Levels.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | 任意正亏损趋零的输入经提取给出 $\lambda^2\mathcal E\le1$ 和真实比较律的总变差极限。对下确界这里只得上界。允许标记在边界。 | [BAG.gauge、Attains](BAGGauge.lean) · [BAG.sequence、Attains.upper](BAGUpper.lean) |
| 引理 2.1 | 每个固定正高度的截面最终以原点为内点。径向幂差极限除以维数后与正文一致，两端对称差为一阶量。 | [BAP.pointwise_full](BAPPoint.lean) · [BAG.ends](BAGRates.lean) |
| 引理 4.1 | 截面包含两体交集或支撑函数满足上界，二者满足其一即可。系数为 $3(1+\lvert2\alpha-1\rvert)^n$。 | [BAD.Enclosed、level_bound](BADHull.lean) |
| 定理 5.1 | $\Gamma_{n,s}>1$ 是三项非负质量比较的最小乘子。正总质量下等号要求 $Q=0$ 且接触比例最优。第 21 篇后来证明实际上下极限之比为一。 | [BAR.global_ratio](BARResult.lean) · [BAQ.scalar、least_factor](BAQScalar.lean) · [BAQ.factor_lt](BAQStrict.lean) |
| 定理 7.1 | $0<\epsilon<\eta<1$。边界标记的恢复律有正二阶系数，能命中所有充分小的亏损预算且步长具有给定渐近比。 | [BAV.energy_eq](BAVEnergy.lean) · [BAV.exact_budget](BAVRecovery.lean) |
| 定理 8.1 | 单面严格下界依赖文中的比较层表示、中心越过阈值及总变差有界性。常数先于比较序列选定。该结论本身不保证对全部比较律取下确界后仍严格。 | [BAT.window_lower](BATLower.lean) · [BAT.cut_price](BATCut.lean) |

## 第 21 篇 [Mixed](Mixed.tex)

| 条目 | 核对结果与范围 | Lean 入口 |
|---|---|---|
| 定理 1.1 | $n\ge2$ 时上下极限相等且严格正、有限。精确常数是正能量多面体对和标记的上确界，放宽第二体不改变值。无需假定某个有限面数的模型取到上确界。 | [BEZ.sharp](BEZResult.lean) · [BEJ.dense、supremum](BEJResult.lean) |
| 引理 2.1 | 先选同一内部价格参数，再对给定直径上限内全部凸体一致控制两个积分最小值之差。 | [BEP.pair、aligned](BEPResult.lean) · [BEP.uniform](BEPUniform.lean) |
| 引理 3.1 | 共同归一化法向族给出一阶及混合导数的有限和。初始面积为零只需非负，正面积时幂次为 $1/(n-1)$。权重延零后再识别漂移系数。 | [BEM.derivative](BEMMixed.lean) · [BEM.Atoms、atoms](BEMAtoms.lean) · [BEN.transport](BENRows.lean) |
| 定理 5.1 | 每个子列可再提取满足四条件的框架，与所有可用框架均饱和等价。全序列结论针对高度开支与偏移项，比较律随框架选取。 | [BEK.Frame、Saturated](BEKBase.lean) · [BEK.extremal_iff、extremal_all_iff、criterion](BEKResult.lean) · [BAR.Spent](BARBalance.lean) |
| 定理 6.1 | $K$ 体积为一、零为内点，标记允许在边界。可达性等价于两层归一化极限，也等价于存在全部高度及峰集都满足所述收敛的实现。分类按最优比值逼近序列给出。 | [BEJ.shape_iff](BEJShape.lean) · [BEL.Extremal、realize](BELResult.lean) · [BEZ.classification、all_heights](BEZResult.lean) |

早期各篇文末的待解问题反映该篇完成时的范围。第 21 篇给出全局变分常数和可达标记形状的充要条件。它没有列举所有维数中的显式最优多面体。第 14、15 篇的立方体示例也不单独断言构造了相应的联合恢复序列。本轮另行运行 [CheckMedian.py](CheckMedian.py)、[CheckJoint.py](CheckJoint.py) 和 [CheckBoundary.py](CheckBoundary.py)，三项有理数检查均通过，独立于 Lean。
