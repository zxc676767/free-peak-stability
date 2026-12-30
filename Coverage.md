# 主文编号结论核对表

下表按[修订主文](Manuscript.tex)中的编号环境排序，括号内为源码行号。新增的自由峰值讨论和补充论文另见[验证说明](README.md)。第 7.3 条的两项最优阶与第 7.4 条的类型见[新增命题导出](logs/section7-statements.log)，锐常数部分另见[第 15 批](logs/section73-statements.log)和[第 16 批](logs/global-statements.log)，其余见[原命题导出](logs/statements.log)。人工建立的对应关系与 Lean 对类型和证明的检查分别记录。 逐条核对见[第 1 至 4 节](Check14.md)、[第 5 至 7 节](Check57.md)和[第 8 节](Check8.md)。

| 编号 | 对应的数学内容 | Lean 入口 |
|---|---|---|
| 定理 1.1 (105) | 对数凹情形下的方差可行域及完整等号条件 | [JI.log_region (15)](JIRegion.lean) · [JI.interval_one (45)](JIRegion.lean) |
| 定理 1.2 (144) | 最优线性常数、高维渐近及局部模量 | [JI.stability (25)](JIStability.lean) · [JI.linear_best (11)](JIStability.lean) |
| 引理 2.1 (296) | 剖面对应、提升律、逆构造 | [BP.radius_profile (22)](BPProfile.lean) · [BP.lifted_stats (80)](BPProfile.lean) · [BP.realize_pR (93)](BPProfile.lean) |
| 引理 3.1 (385) | 消除独立指数噪声 | [BL.remove_ae (49)](BLVersion.lean) |
| 定理 3.2 (435) | 原信息及提升信息的双侧极值与取等 | [BL.extremal (23)](BLExtremal.lean) · [BL.boundaries (52)](BLExtremal.lean) · [BL.complete_equality (27)](BLEquality.lean) |
| 注记 3.3 (478) | 等号层集的位似和移动中心 | [PR.AffineRange.moving (36)](PRMoving.lean) · [BL.low_geometric_iff (16)](BLEquality.lean) |
| 定理 3.4 (585) | 中心凸序及方差比较 | [ND.Law.centered (57)](CenteredInformation.lean) |
| 推论 3.5 (669) | 高维分离及无统一模函数 | [BL.separation_laws (18)](BLLimits.lean) · [BL.paper_limit (34)](BLPaperD.lean) · [BL.paper_no_modulus (41)](BLPaperD.lean) |
| 定理 4.1 (741) | 多矩约束下的端点与唯一性 | [MT.constrained (14)](MTConstrained.lean) · [MT.spline_unique (36)](MTCompare.lean) · [MT.singleton_iff (32)](MTRange.lean) |
| 注记 4.2 (917) | 线性化和切比雪夫性质 | [MT.linear_reduction (51)](MKLinear.lean) · [MT.transformed_chebyshev (51)](MKCheb.lean) |
| 推论 4.3 (935) | 有限个Rényi数据、信息律的等号判据 | [MT.renyi (44)](MTRenyi.lean) · [MT.entropy_extremal_iff (26)](MTEnds.lean) · [MT.entropy_law (27)](MTSame.lean) |
| 引理 5.1 (1021) | 同峰值族的精确投影 | [TD.paper_projection (34)](TPPaper.lean) |
| 定理 5.2 (1056) | 最优线性熵稳定性及取等 | [TS.linear (13)](TSSharp.lean) · [TS.linear_eq (23)](TSSharp.lean) · [TS.optimal (47)](TSSharp.lean) · [JY.likelihood_mixture (15)](JYMixture.lean) |
| 定理 5.3 (1140) | 高维最优常数与截点渐近 | [TS.asymptotic (28)](TSAsymptotic.lean) · [JY.mean_cutoff (32)](JYMeanLimit.lean) |
| 定理 6.1 (1220) | 局部模量、全部等号、最优常数和指数 | [V.stability (19)](VSharp.lean) · [V.sharp_witness (35)](VSharp.lean) · [V.optimal_power (23)](VOptimal.lean) · [V.no_little_o (13)](VOptimal.lean) |
| 引理 6.2 (1239) | 严格性、连续性与平顶族渐近 | [V.gap_pos (36)](VEquality.lean) · [V.gap_continuous (43)](VEquality.lean) · [V.flat_limit (10)](VFResult.lean) |
| 引理 6.3 (1285) | 匹配模型与误差控制 | [V.comparison_all (48)](VCResult.lean) |
| 定理 7.1 (1465) | 中心极限定理阈值、有限维及同一过程的反例 | [JB.threshold (17)](JBThreshold.lean) · [JM.finite_iff (44)](JMThreshold.lean) · [JM.infinite_iff (29)](JMThreshold.lean) · [JM.process_example (38)](JMProcess.lean) |
| 注记 7.2 (1691) | 三阶矩的收敛和第三累积量条件失效 | [JP.third_moments (31)](JPConverge.lean) · [JP.not_small (40)](JPConverge.lean) |
| 定理 7.3 (1770) | 最佳公共系数与渐近取等分类，维数项和亏损项的阶分别最优 | [Z7D.linear_raw (65)](Z7DVersion.lean) · [Z7.linear_bound (38)](Z7LResult.lean) · [Z7N.uniform (139)](Z7NLower.lean) · [Z7N.no_smaller_dimension (50)](Z7NResult.lean) · [Z7D.uniform_deficit (108)](Z7DGap.lean) · [Z7D.no_sublinear_replacement (14)](Z7DOptimal.lean) · [Z8B.certified_optimum (50)](Z8BOptimum.lean) · [Z9.pair_data (31)](Z9Close.lean) · [Z9.optimum (21)](Z9Result.lean) · [Z9.raw_least (38)](Z9Raw.lean) · [Z9.raw_strict (45)](Z9Result.lean) · [Z9.classification (52)](Z9Result.lean) · [Z9.raw_iff (61)](Z9Result.lean) · [Z9.realization (70)](Z9Result.lean) · [Z9.raw_gap (50)](Z9Raw.lean) · [Z9.raw_ratios_eq (63)](Z9Raw.lean) · [Z9.raw_dimensional (75)](Z9Raw.lean) · [Z9.raw_quantile_eq (86)](Z9Raw.lean) · [Z9.extremal_formula (96)](Z9Raw.lean) · [Z9.raw_strong_iff (115)](Z9Raw.lean) · [Z9.raw_classification_full (130)](Z9Raw.lean) |
| 定理 7.4 (2826) | 同一过程每个前缀的方差精确相等，块端非高斯极限 | [Z7P.full_cert (15)](Z7PRealize.lean) · [Z7N.weak (74)](Z7NLimit.lean) · [Z7N.normalized_limit (13)](Z7DLimit.lean) · [Z7N.exact_process (20)](Z7NResult.lean) |
| 定理 8.1 (2967) | 三维起的反例及指定指数 | [Cap.prescribed (54)](CapSign.lean) · [Geometry.higher_failure (38)](Counterexample.lean) · [JX.curvature_by_taylor (55)](JXTaylorSign.lean) |
| 命题 8.2 (3139) | 最低维数、平面锐界和等号分类 | [Dimension.classification (16)](Classification.lean) · [Geometry.SDensity.equality85 (99)](DensityEquality.lean) · [Geometry.density_minimum85 (45)](DensityExtrema.lean) |
| 注记 8.3 (3433) | Mellin反例及指数矩适用区间 | [MellinCap.remark83 (69)](MellinCap.lean) · [Dimension.Density.remark83_full (15)](Section8Closure.lean) |
| 命题 8.4 (3517) | 辅助量锐不等式、余量和全部取等者 | [aux_sharp (46)](Sharp.lean) · [aux_equality (82)](Sharp.lean) · [Geometry.density_best_constant86 (78)](DensityExtrema.lean) |
| 引理 8.5 (3629) | 加权前缀比较与严格性 | [Compare.lemma85 (25)](GeneralLemma.lean) |
| 定理 8.6 (3679) | 双约束锐界及上端点 | [Geometry.theorem86 (40)](Theorem86.lean) |
| 命题 8.7 (3854) | 辅助量下端点、完整密度分类与退化情形 | [Geometry.proposition87 (51)](Minus87.lean) · [Geometry.minus_family_iff (46)](MinusGauges.lean) · [Geometry.minus_zero (77)](MinusGauges.lean) |
| 推论 8.8 (3902) | 固定比例下最优系数、阈值与等号分类 | [Geometry.corollary88 (56)](FixedDensity.lean) |
