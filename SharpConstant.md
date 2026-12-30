# 定理 7.3 的最佳公共系数

[主文第 21 至 34 页](Manuscript.pdf#page=21) · [正文源码](Manuscript.tex) · [两项最优阶与定理 7.4](Section7.md) · [完整构建命令](README.md)

## 结论与适用范围

设 $X$ 服从 $n\ge1$ 维对数凹概率密度 $f$，$v=\operatorname{Var}(-\log f(X))>0$，$H$ 是中心化并除以标准差后的信息量，$D$ 是 $H$ 与标准正态的 Kolmogorov 距离。这里的目标是 $D/(n^{-1/2}+1-v/n)$ 的上确界。两项之和的公共系数和分别给两项选取系数是不同的问题。

取单位率指数变量 $E$，令 $B_a=(a-E)_+$，$p=e^{-a}$，$m=a-1+p$，$V=1-2ap-p^2$。定理 7.3 给出的最优公共系数为

$$
C_*=\max_{a>0} \left[p-\Phi(-m/\sqrt V)\right],\qquad
0.53039086412<C_*<0.53039086413.
$$

最大点 $a_*$ 唯一，是 $(0,1/4)$ 内满足下式的唯一解。

$$
(e^a+e^{-a}-2-a^2)\exp(-m^2/(2V))=\sqrt{2\pi}V^{3/2}.
$$

数值近似为 $a_*\simeq0.03206288322272$。固定有限维的任何允许密度均不取等。比值趋于 $C_*$ 当且仅当维数趋于无穷且 $H$ 依分布趋于 $(B_{a_*}-m)/\sqrt{V}$，其中 $m,V$ 在 $a_*$ 处取值。这时 $v\to0$，共同秩下的分位数也在 $L^2(0,1)$ 收敛。极限分布左端约为 $-0.1559028052$，该点质量约为 $0.9684456812$，连续部分一直延伸到约 $9.6731245937$。这些近似值仅用于解释，Lean 的严格数值结论是上面的 $C_*$ 区间。此分类针对信息律，不要求不同密度拥有同一种几何形状。


当 $v>\sqrt n$ 时，以上比值至多为 $0.53$，与 $C_*$ 严格分离。$0.53$ 在这里仅用作排除高方差区间的上界。固定维数的上确界随维数趋于无穷时收敛到 $C_*$。具体构造在单位球上为常数，在外壳按 $\exp(-(\|x\|-1)/a_*)$ 衰减，在半径 $1+a_*/n$ 外截断，最后归一化。每个正维数的内球和外壳都有正质量。Lean 通过水平集体积函数证明存在性，核验方差最终为正及比值收敛。

## 如何从真实密度核对高方差证明

下表省略命名空间 `Planar`。每行的假设由后续合成定理逐项满足。[Z9Close.lean](Z9Close.lean) 的 `pair_data` 没有添加关于信息律、耦合或积分恒等式的外部假设。

| 步骤 | 关键检查 | 入口 |
|---|---|---|
| 原信息律与加入独立指数变量后的信息律 | 共同参考测度保留零点原子。交叉乘积的次序在斜率为零时仍成立 | [Z9R.information_pair](Z9RPair.lean) |
| 分位数积分 | 原信息量的 Gamma 收缩与中位数界分别证明，二维的下界单列 | [Z9U.contraction](Z9UResult.lean) · [Z9G.bracket](Z9GMedian.lean) · [Z9T.splits](Z9TSplits.lean) |
| 秩分割的质量与混合矩 | 先控制正负部分的质量上确界，再把超过原信息律有限上端的提升质量分给上段。即使水平集体积已变为常数，该部分也要保留 | [Z9M.sup_negative](Z9MSup.lean) · [Z9T.singular](Z9TSingular.lean) · [Frame.last_split](Z9Close.lean) |
| 两个耦合 | 分别验证概率测度、有限测度、次序以及所有有界可测测试函数的边际公式 | [Frame.marginals](Z9Marginal.lean) · [Z9.actual_pair](Z9Tail.lean) |
| Stein 恒等式 | 用区间积分验证原方向及反射方向，含正态分布函数测试核在阈值处的跳跃修正 | [Z9SStein](Z9SStein.lean) · [Marginals.pairing](Z9SPairing.lean) |
| 统一估计 | 同时构造 `Splits` 与 `Pairing`，得到 `PairData`，再推出 `SteinData` 和高方差上界 | [Z9.pair_data 与 Z9.gap](Z9Close.lean) · [PairData.stein](Z8LBridge.lean) · [SteinData.gap](Z8KCertificate.lean) |

## 锐常数与极限的逻辑核对

1. [唯一性](Z8BUnique.lean)、[导数检验](Z8BMotion.lean)和[数值包围](Z8BOptimum.lean)确定标量最大值。低方差段有 $n^{-1/2}+1-v/n\ge1$。分母等于一时仍须排除信息律本身达到单侧尾界的情形，见[加权分布函数的约束](Z8AExclude.lean)和[低方差严格性](Z8CBridge.lean)。
2. [Z9.optimum、least、strict](Z9Result.lean) 证明全局极值及有限维严格性。[Z8B.actual](Z8BShape.lean)、[Z8C.sharp_sequence](Z8CLow.lean) 和 [Z9.realization](Z9Result.lean) 给出同一最优值的可实现下界。
3. [Z9.classification](Z9Result.lean) 给出充要条件。[Z8C.Weak.small](Z8CWeak.lean) 排除正方差极限，[Z8C.Weak.strong](Z8CStrong.lean) 控制共同秩下的二阶收敛。
4. [Z8C.raw_transfer](Z8KRaw.lean) 逐点保留标准化分布函数，同时保留方差、距离和比值。原代表的[最小常数与高段界](Z9Raw.lean)、[严格性和弱收敛充要条件](Z9Result.lean) 使用原函数的负对数。原密度的逐维上确界极限、标准化截断指数律的分位数公式及完整渐近分类现由 [Z9.raw_dimensional、extremal_formula、raw_strong_iff 和 raw_classification_full](Z9Raw.lean) 直接给出。弱收敛在此用极限分布函数全部连续点上的收敛定义。没有要求逐点更改支撑边界或密度必须径向对称。

## 查重与审稿意见

详细的逐项对照、复核范围及检索限制见[投稿前复核](Review.md)。

公开检索截至 2026 年 12 月 30 日。检索覆盖 GitHub 可索引的代码和文稿、arXiv 及出版页面。采用 `varentropy`、`Kolmogorov`、`log-concave`、`Stein`、`gamma`、`log-concave CDF`、`volume_rank_profiles`、`li-logconcave-information-content` 的组合，另查常数与最优参数的数值片段 `0.530390864` 和 `0.032062883`。数值检索有无关数据文件命中，不能作为独立的优先权证据。

| 对照材料 | 与本稿的关系 |
|---|---|
| [Rychlik，命题 4](https://doi.org/10.1137/S0040585X97979664) 和 [Faridafshin 等，附录 A](https://doi.org/10.1016/j.strusafe.2017.02.003) | 分位数矩界及端点问题属于先行工作。 |
| [Grechuk 与 Zabarankin，定理 6.1](https://arxiv.org/pdf/2612.03524) | 对数凹 CDF 的单侧锐界直接重合。写成 $p=e^{-a}$ 后得到本稿标量目标的来源，不宜把该尾界及对应截断指数律本身列作首创。 |
| [Wu，Twin comparisons](https://github.com/yoyo-wu98/mathematical-monographs/blob/dd6a6281cb3c3d1175391d6fd423193672fb5563/papers/01_volume_rank_profiles/volume_rank_profiles.tex) | 高段使用原始信息律与 Gamma 分位数的收缩，含初始原子。正文注明来源，Lean 独立证明所需形式。 |
| [Kravatskiy 的反例](https://github.com/alexlegeartis/MathNotSlop/blob/cb3b22901371a3603cd2ac927da185cb4f94df72/results/probability-and-statistics/li-logconcave-information-content-central-limit/note.tex) | 对中心极限定理猜想的否定已有先例。本稿问题是给定误差界的最佳数值系数和全部渐近取等序列。 |
| [Berg 与 Pedersen](https://arxiv.org/abs/math/0411282) | Gamma 中位数的 Chen–Rubin 不等式已有证明。文中另证所需的整数参数估计。 |

现有检索未找到直接给出同一归一化下常数、真实信息律实现与不取等障碍、高方差严格间隙及完整极限分类的工作。单独把已知单侧界减去标准正态分布函数并优化，原创性有限。论文的关键应放在真实信息律的限制及整个方差范围内的匹配。公开检索不能排除表述不同、尚未被索引或未公开的证明。

本次复核特别检查了以下容易误用的极限和端点。

- 用极限原子的右侧连续点证明下极限，不要求 CDF 在跳点收敛。指数加权 CDF 的对数凹性排除正方差输入取等。
- 在提升变量的下端点，反向误差先使用连续的提升分布函数取右极限。原始分布可能有原子，不能用其右极限代替左极限。
- 两个符号测度都保留半径终端平台之后的尾项。反射到负变量时同时改变导数方向，正则二阶导积分中的开闭端点差仅在可数点出现。
- 严格不等式对所有允许的单一密度成立，不排除一列密度逼近最优值。给出的构造在每个充分大维数可用。


## 验证记录

- [第 15 批索引](Section73Index.tsv)收录 125 个模块，含 1,927 条公开命题及 142 项定义、结构或归纳类型。[审计](logs/section73-audit.log)覆盖 3,905 个安全声明。[重放](logs/proof-replay15.log)核验 3,903 个声明，其中 3,537 个为定理。两项未重放的编译器辅助声明是 `Planar.Z8I.num._unsafe_rec` 与 `Planar.Z8I.oddprod._unsafe_rec`，均非定理。
- [第 16 批索引](GlobalIndex.tsv)收录 49 个模块，含 242 条公开命题和 62 项定义或结构。[审计](logs/global-audit.log)与[重放](logs/proof-replay16.log)覆盖全部 503 个安全声明，含 363 个定理。两批审计的传递公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
- 公开命题计数含 1,383 条有理区间的逐盒验证。可直接查阅[第一部分签名](logs/section73-statements.log)、[定义](logs/section73-definitions.log)、[第二部分签名](logs/global-statements.log)和[定义](logs/global-definitions.log)。两批的构建清单由本次编译记录整理。全部 16 批的审计与重放结果见[全量复核记录](Fresh.md)。
- 在工程根目录运行 `python CheckSharp.py`、`python CheckLift.py` 和 `python CheckStein.py` 可独立复算有理数估计。`python Approximate.py` 仅用于显示小数。可在工程副本中依次执行 `python -B GenerateBoxes.py write`、`python -B GenerateBoxes.py join` 重新生成 17 个 Lean 文件，再用 `python CheckBundle.py` 核对摘要。证明正确性由 Lean 内核检查，脚本不充当公理。
