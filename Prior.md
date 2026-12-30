# 标记多面体上的真实距离与高维极限问题

> 本页记录旧版工程的发布范围。现版已全部重新编译，最新审计结果见[全量复核记录](Fresh.md)。

[第二十篇补充稿](Tents.pdf) 共七页，对应[合订本](Research.pdf)第 170 至 176 页。[定理索引](Supplement.md)列出本轮新增的 215 个公开证明。[证明范围](Scope.md)说明全局结论仍依赖哪些假设。文稿中各篇使用独立记号，早期文章列出的未决问题按后续文章更新。

## 无条件通过 Lean 的结果

设实际维数 n ≥ 2，1+ns > 0。固定有内部的紧多面体 K₀、任意 p ∈ K₀ 和有内部的紧凸体 P。取层集为 T(y)(K₀−p)+dP 的任一合法输入 f_d。D 表示对所有自由峰值比较密度取下确界的总变差距离。V∂ 为[第十九篇](Cones.pdf)的联合最小费用。

- [BDW.distance](BDWDistance.lean) 证明 D(f_d)/d → V∂/(2|K₀|)。峰点可以同时落在多个面上，P 无需为多面体。结合 [BCQ.premium](BCQDual.lean)，严格加价的充要条件是每个普通最优拟合至少在一个接触面上留下负余量。
- [BDW.budget](BDWBudget.lean) 给出每个充分小的正亏损预算下的精确实现。[BDW.cluster](BDWCluster.lean) 给出近最优比较序列的参数子列结论。
- [BDP.least](BDPResult.lean) 和 [BDZ.positive](BDZPositive.lean) 证明多面体路径首项的最优常数 C_pol 严格为正且不超过全局下极限。[BDZ.family](BDZFamily.lean) 选择一族真实输入，其亏损精确等于预算，归一化距离趋于 C_pol。多面体可随预算变化。
- [BDZ.extraction](BDZResult.lean) 从任意正亏损趋于零的输入序列中同时抽取比较密度、能量预算和[带标记的恢复多面体列](BDNResult.lean)。原多面体承担能量，加入标记点所得的多面体承担真实接触条件。两种标记沿几乎所有径向最终一致。
- [BDK.solve](BDKResult.lean) 证明离散面积问题的单位体积极小元存在、所有指定法向均产生真面及面积比例关系。

## 尚待验证

第二十篇第 5、6 节提出不受限变分公式的证明。[BDZ.reduction](BDZResult.lean) 使用假设 hg，[BDZ.extremal_iff](BDZCriterion.lean) 使用假设 hx。二者都需要 [BDZ.Tests](BDZModel.lean) 的几何构造。不得据此把全局上下极限相等、无条件全局最优常数或全部极值形状记为已在 Lean 中证明。尚未上传 GitHub。

## 复现

本版使用 Lean 4.19.0。mathlib 的版本固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。归档不含构建缓存。进入解压后的项目根目录，使用 Python 3.11 或更高版本进行文件校验。Lean 构建需要依赖缓存或网络。

```powershell
python CheckBundle.py
lake exe cache get
lake build
lake env lean ProofAudit.lean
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
lake env lean Statements.lean
lake env lean Definitions.lean
```

- [项目构建](logs/final-build.log)和[增量记录](logs/build.log)覆盖 2,926 个项目模块。本轮新增 84 个模块、215 条公开命题和 43 项定义或结构。
- [公理审计](logs/proof-audit.log)检查 19,730 个安全声明的传递依赖，允许的公理为 propext、Classical.choice 和 Quot.sound。另对所有新增公开命题执行逐项检查。
- 十二批内核重放覆盖 19,726 个声明，包括全部 15,372 个定理声明。前十一批沿用源码未改动的历史记录。本轮[第十二批](logs/proof-replay12.log)核验 376 个声明。第二、四批合计略过四个编译器生成的非定理辅助声明，名称在对应日志中。
- [索引](Index.tsv) 收录 10,170 条公开命题。可查看[完整类型](logs/statements.log)和 [2,683 项定义或结构](logs/definitions.log)。
- [CheckBundle.py](CheckBundle.py) 核对源码、摘要、索引、日志、论文中的 Lean 引用及随附算例。文件校验本身不运行 Lean。重新编译[第二十篇](Tents.tex)时请运行两次 pdfLaTeX，再用安装了 pypdf 和 reportlab 的 Python 执行 [Assemble.py](Assemble.py)。
