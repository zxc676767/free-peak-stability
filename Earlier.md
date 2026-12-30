# 任意多面体上的自由峰值下界

> 本页记录旧版工程的发布范围。现版已全部重新编译，最新审计结果见[全量复核记录](Fresh.md)。

本版新增[第十九篇补充稿](Cones.pdf)，对应[合订本](Research.pdf)第 165 至 169 页。[证明入口](Supplement.md)按主题列出 83 项公理核查的源码与行号。[结论范围](Scope.md)区分三个问题的量词，说明哪些方向仍缺证明。

## 这次证明了什么

设 K 是 n 维有内部的紧多面体，p 是其中任意一点，P 是有内部的紧凸体。n ≥ 2，1+ns > 0。输入密度的高度 y 层集为 T(y)(K−p)+dP，T(y) 是从 0 到 y 对 exp(−sz) 的积分。把 K−p 写成无冗余的半空间交 ℓᵢ ≤ hᵢ。接触面指 hᵢ = 0 的面。允许 p 同时属于多个面。

- [BCW.distance](BCWDistance.lean) 证明对全部合法比较密度取总变差下确界后，距离除以 d 的下极限仍至少为 V∂/(2|K|)。V∂ 是按接触面与普通面分别计价的联合最优值。Vₒ 表示所有面都用普通价格的最优值。
- [BCQ.premium](BCQDual.lean) 给出 V∂ > Vₒ 的充要条件。对每个普通联合最优拟合 (β,x)，至少有一个接触面满足 ℓᵢ(x) > max_{z∈P} ℓᵢ(z)。在此条件下，[BCW.survival](BCWSurvival.lean) 给出统一 ε > 0，使每个实现的真实距离在 d 充分小时至少为 (Vₒ/(2|K|)+ε)d。阈值可依赖具体实现。
- [BCQ.dual](BCQDual.lean) 把 V∂ 写成达到最大值的对偶问题。[BCQ.unique](BCQUnique.lean) 证明正值时最优检验参数唯一。[BCQ.classify](BCQClassify.lean) 和 [BCQ.asymptotic](BCQAsymptotic.lean) 分别刻画有限维拟合的等号和渐近等号。[BCW.cluster](BCWCluster.lean) 对达到下界的真实比较序列给出必要的子列条件。
- [BCW.global](BCWDistance.lean) 在 Q(K,K,P)>0 时给出不受限全局下极限的下界 V∂/(2|K|√Q)。[BCW.certificate](BCWDistance.lean) 允许用任一对偶可行点直接证明相应的下界。

## 验证范围

一般多面体的真实距离匹配上界、三维及以上任意近极值序列的归约、不受限全局上下极限相等、全局最优常数与所有极值形状仍未解决。上版[截角立方体定理](Prisms.pdf)给出特殊族的精确距离。当前全量验证针对列入 Lean 项目的声明。自然语言全文与形式化陈述的一致性、研究首创性和期刊录用由不同的审查决定。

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
lake env lean Statements.lean
lake env lean Definitions.lean
```

- [项目构建](logs/final-build.log) 与[增量记录](logs/build.log) 覆盖 2,842 个项目模块。本轮增加 83 个模块和 234 条公开命题。
- [公理审计](logs/proof-audit.log) 遍历 19,354 个安全声明的传递依赖，允许的公理为 propext、Classical.choice 和 Quot.sound。另检查 83 个主要入口。
- 十一批内核重放覆盖 19,350 个声明，包括全部 15,060 个定理声明。前十批沿用源码未改动的历史记录。本轮[第十一批](logs/proof-replay11.log)核验 352 个声明。第二、四批合计略过四个编译器生成的非定理辅助声明，名称在对应日志中。
- [索引](Index.tsv) 收录 9,955 条公开命题。可查看[完整类型](logs/statements.log)和 [2,640 项定义](logs/definitions.log)。
- [CheckBundle.py](CheckBundle.py) 核查文件摘要、源码、索引、构建与检查日志、论文中的 Lean 引用及随附算例。文件校验本身不运行 Lean。重新编译[第十九篇](Cones.tex)时请运行两次 pdfLaTeX，再用安装了 pypdf 和 reportlab 的 Python 执行 [Assemble.py](Assemble.py)。
