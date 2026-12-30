# 投稿前复核记录

本次复核以 [6d2b564](https://github.com/zxc676767/free-peak-stability/tree/6d2b564e140c54241a2c4afba8aff1b7d467bd31) 为基线。主文 [PDF](Manuscript.pdf) 共 49 页，定理 7.3 的陈述在第 21 至 22 页，证明与形式化说明延续到第 34 页。全篇 29 个编号结果的入口见[对应表](Coverage.md)。

## 定理 7.3 的审稿结论

在文中给定的归一化和输入类下，没有发现改变锐常数、有限维严格性或渐近分类的反例。最重要的形式化修订是把逐维上确界和分位数结论直接写在原密度上。下面的名字省略命名空间 Planar。最优性均指 $n^{-1/2}+1-v/n$ 的公共乘数，固定维数、固定方差的最坏距离不在结论中。

| 需要排除的漏洞 | 核对及修订 | 形式化入口 |
|---|---|---|
| 允许的密度代表被缩小 | 原函数只需非负、积分一、对数在正集上凹。转移保留方差和每个阈值处的标准化分布函数。反向包含由上半连续代表本身给出 | [Raw 和 raw_transfer](Z8KRaw.lean)、[same_input 和 raw_ratios_eq](Z9Raw.lean) |
| 把局部驻点当成全局最大点 | 先排除参数的两个外侧区间，再在内部用导数检验量的严格单调性。数值证书只用于定位与包围 | [optimal_parameter](Z8BUnique.lean)、[test_strict](Z8BMotion.lean)、[certified_optimum](Z8BOptimum.lean) |
| 将对数凹分布函数的尾界直接用于加权比值 | 在 $v\le\sqrt n$ 分母至少为一。在 $v>\sqrt n$ 单独证明比值不超过 $0.53$，低于 $C_*$。此处不主张 $0.53$ 最优 | [low_strict](Z8CBridge.lean)、[pair_data 和 gap](Z9Close.lean)、[raw_gap](Z9Raw.lean) |
| 原点原子或有限上端截掉了提升质量 | 共同参考测度保留原子，秩分割把原支撑右侧的提升质量计入上段。Stein 恒等式分正向与反射两次检查 | [information_pair](Z9RPair.lean)、[singular](Z9TSingular.lean)、[pairing](Z9SPairing.lean) |
| 上确界被误作最大值 | 极限律的指数加权分布函数在内部严格对数凸，正方差下与必需的对数凹性冲突。常值序列给出不取等。真实密度序列给出下界 | [Weak.small](Z8CWeak.lean)、[raw_strict 和 realization](Z9Result.lean)、[raw_least 和 raw_dimensional](Z9Raw.lean) |
| 在极限原子处错误使用弱收敛 | 从原子右侧取连续点，再令其下降到原子。极限分布其余各点无原子。分位数用原分布函数的下广义逆定义 | [atom_free](Z8CWeak.lean)、[raw_quantile_eq 和 extremal_formula](Z9Raw.lean) |
| 必要性被写成充要性 | 弱收敛与共同秩的均方收敛等价，二者任一配合维数发散即充分。信息方差趋零是推论，单独使用并不构成判据 | [raw_iff](Z9Result.lean)、[raw_strong_iff 和 raw_classification_full](Z9Raw.lean) |

用 $E$ 表示单位率指数变量。唯一的极限律为 $(a_*-E)_+$ 中心化再除以自身标准差后的分布。极限分布唯一不排除不同形状的水平集。正文用欧氏球写出一个具体密度并逐维检查内球和外壳均有正质量。Lean 由水平集体积实现构造序列，证明方差最终为正，这已足够推出逐维上确界的极限。没有把这个存在性证明解读为对任意几何代表的逐点公式验证。

## 证明核对范围

- 第 1 至 3 节复核信息量的平移、截断律与平顶律及凸序比较的等号范围。第 4 至 6 节检查矩约束、可行边界和固定峰高下两类稳定性结论。第 6 节引用的自由峰值补充论文沿用独立的[证明索引](Supplement.md)。
- 第 7 节澄清标准化与未标准化信息量的区别。过程的对数凹性在 Lean 中对紧集表述，正文用内正则性推广到 Borel 集。第 8 节复核维数分类、三维例子的整数差值和向高维转移，保留与已有定理的区分。
- [CheckSharp.py](CheckSharp.py) 用有理数独立复核标量估计，包括 Machin 恒等式的级数截断、指数函数余项和导数误差。[CheckLift.py](CheckLift.py) 复现 259 与 1,124 个末端区间。[CheckStein.py](CheckStein.py) 复算正文中的网格估计。Lean 对协方差项结合正态尺度变化与 Mills 比下界作另一证明。两者论证不同，最终界相同。
- 本次以 Lean 4.19.0 和固定的 mathlib 依赖检查更新模块及总入口，重跑了第 14、15、16 批公理审计和内核重放。三批共重放 4,807 个声明，其中 4,198 个定理声明。第 15 批两项未重放的编译器辅助定义见[日志](logs/proof-replay15.log)。第 1 至 13 批沿用源码未变的存档。自然语言与形式化命题的对应仍依赖人工可核对的逐项论证。

## 先行成果和可主张的范围

截至 2026 年 12 月 30 日，检索 arXiv 的标题、摘要、相关全文，检索 GitHub 默认分支可见的代码和文稿，并打开最相关的原稿对读。英文关键词包括 varentropy、log-concave、information content、normal approximation、Kolmogorov、Stein、Gamma contraction、variance deficit、log-concave CDF 和作者名。另查十进制片段 0.53039086412、0.530390864128839 和 0.032062883222。小数检索仅作为辅助，GitHub 的默认搜索未稳定收录本仓库本身，零命中不能证明优先权。

| 来源 | 已有内容和区别 |
|---|---|
| [Rychlik 的命题 4](https://doi.org/10.1137/S0040585X97979664)、[Faridafshin 等的附录 A](https://doi.org/10.1016/j.strusafe.2017.02.003)、[Grechuk 与 Zabarankin 的定理 6.1](https://arxiv.org/pdf/2612.03524#page=20) | 对数凹分布函数的单侧锐界及其端点分布有直接先例。写成 $p=e^{-a}$ 就出现相同的截断指数律。该尾界及分布本身不作原创主张。 |
| [Wu 的 Twin comparisons 及 Sharp envelopes](https://github.com/yoyo-wu98/mathematical-monographs/blob/dd6a6281cb3c3d1175391d6fd423193672fb5563/papers/01_volume_rank_profiles/volume_rank_profiles.tex) | 原信息量与 Gamma 变量的分位数收缩已有证明。本文为高方差段独立给出所需情形。第 3 节的中心凸序可从该比较推出。 |
| [Kravatskiy 的方差等号与稳定性](https://github.com/alexlegeartis/MathNotSlop/blob/cb3b22901371a3603cd2ac927da185cb4f94df72/results/probability-and-statistics/li-varentropy-equality-gamma-contraction/note.tex)和[中心极限反例](https://github.com/alexlegeartis/MathNotSlop/blob/cb3b22901371a3603cd2ac927da185cb4f94df72/results/probability-and-statistics/li-logconcave-information-content-central-limit/note.tex) | 提升收缩、阈值和反例已有来源。本文区分原有定性极限与任意正方差下的最小公共系数、逐维极限及所有渐近取等序列。 |
| [Madiman 公开目录](https://mokshaymadiman.wordpress.com/publications/) | 复核时与 Dongbin Li 的 A CLT for information content 仍列于 In Preparation 栏。不能凭目录判断未公开手稿内容。 |
| [Fradelizi、Li 与 Madiman](https://arxiv.org/abs/1512.01490v4) | 第 8 节区分归一化拉普拉斯变换的对数凹性与较弱的中心化指数矩界。不能把后一界表述为对前一问题的肯定解答。 |

此次检索没有发现给出定理 7.3 整组结论的同题文献。投稿时最有力的区分在于证明限制到真实信息律后仍能实现同一上确界、排除正方差取等，并在分母可能小于一的区间建立严格间隙。没有检索到重合不能排除未公开、未索引或名称不同的结果。
