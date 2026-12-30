# 第 7 节定理 7.3 与 7.4 的证明核对

[主文 PDF](Manuscript.pdf#page=21) 第 21 至 35 页给出两条定理。本页核对第 14 批涵盖的线性界、两个最优阶与单一过程构造。锐常数和渐近分类见[第 15、16 批核对](SharpConstant.md)。点击下表的文件可查看证明。完整的 [Lean 签名](logs/section7-statements.log)、[定义](logs/section7-definitions.log)与[逐项行号](Section7Index.tsv)可单独下载。下文省略名称开头的 Planar。

## 定理 7.3

设信息量为 $I=-\log f(X)$，方差为 $v>0$，亏损为 $d=1-v/n$。记 $D$ 为 $(I-\mathbb E I)/\sqrt v$ 到标准正态的 Kolmogorov 距离。证明给出绝对常数 $C_0$ 使得

$$D\le C_0(n^{-1/2}+d).$$

| 要检查的步骤 | 核对结果 | Lean 入口 |
|---|---|---|
| 原始密度 | 凸支撑边界的改动不影响抽样测度、熵、方差及分布函数。直接使用原始密度的负对数，无需额外假设上半连续性 | [Z7D.usc_version 和 Z7D.linear_raw](Z7DVersion.lean) |
| 分位数收缩 | 同一秩上，中心化的 Gamma 变量 $A$、提升变量 $B$ 以及差 $A-B$ 同向单调，故 $\mathbb E[A(A-B)]\le n-v$ | [Z7.contract 和 Z7.paired](Z7LQuant.lean) |
| 式 (7.4) | 对齐分位数为 $x,y$。截取两者之间的斜坡函数，分开处理 $y<x$、反射和相等情形。只需控制加权期望，无需假设每个分位移都有统一绝对上界 | [Z7.poscov](Z7LCov.lean) 和 [Z7.Pair.high](Z7LClip.lean) |
| Gamma 积分 | 令 $N=n+1$。乘以 Gamma 变量把形状从 $N$ 提升到 $N+1$，两项都减 $N$。再用指数增量将正部函数差化为区间概率 | [Z7.ramp_bias](Z7LGamma.lean) 和 [Z7.price_formula](Z7LCDF.lean) |
| 回到原分布 | 分位数夹逼推出一致分布函数控制。去掉独立指数时保留原子，并将尺度改回 $\sqrt v$ | [Z7.lifted_linear](Z7LLift.lean)、[Z7.denoise](Z7PNoise.lean) 和 [Z7.linear_bound](Z7LResult.lean) |

### 两项最优性

1. **零亏损。** 对每个 $n\ge16$，独立标准指数的乘积密度有 $v=n$。在标准化 Gamma 分布函数的三个点 $-1/4,0,1/4$ 作二阶差分，正态项恰好消失。[Z7N.uniform](Z7NLower.lean) 给出 $D\ge1/(1024\sqrt{2\pi n})$。[Z7N.no_smaller_dimension](Z7NResult.lean) 因而排除任何统一的 $o(n^{-1/2})$ 替换。

2. **小正亏损。** 先固定 $d_0$ 和维数门槛，再对每个充分大的 $n$ 和每个 $0<d<d_0$ 选择截断点。截断方差的连续性和端点夹逼已足够。若 $U$ 是标准化指数和，$h=-\mathbb E[U\mid U\le t]$，则 $d=(n^{-1/2}+t+h)h$，从而 $t^2\mathbb P(U>t)\le d$。在标准化点 1，正态尺度改变至少贡献 $4ad$，删去的质量至多为 $ad$。这里 $a=\phi(1)/8$，$\phi$ 是标准正态密度。[Z7D.uniform_deficit](Z7DGap.lean) 对真实密度给出 $v=(1-d)n$ 和 $D\ge3ad-(4+6/\sqrt{2\pi})/\sqrt n$。[Z7D.no_sublinear_replacement](Z7DOptimal.lean) 排除任何统一的 $o(d)$ 替换，并允许预先指定维数下限以及任意小的 $n^{-1/2}/d$ 上限。

当 $d$ 与 $n^{-1/2}$ 相近或更小时，第二个下界可能没有正值。两类例子分别说明两个阶数都不能改进。[最小公共系数](SharpConstant.md)由另一组渐近极值序列确定。这里不主张给出每个固定 $(n,d)$ 下的最坏距离。

## 定理 7.4

对任意固定的 $0<\beta<1$，先选取同一个无限维概率律，再对所有 $n\ge1$ 验证 $v(X^{(n)})=\beta n$。构造使用显式潜变量和独立 Gamma 坐标。早期分析草稿的隐式倾斜方法没有用作本定理的形式证明。

1. **真实联合律。** 设 $c=\sqrt\beta$，块首为 $X=1-\exp(-(1-c)E)$。后续坐标是 $R(X)^\gamma G_i^{a_i}$。Gamma 变量幂变换的雅可比消去了原密度的幂因子。形状界 $0<a_i$ 和 $a_i+\gamma\le1$ 保证透视函数论证有效。见 [Z7P.shape](Z7PShape.lean) 和 [Z7P.full_cert](Z7PRealize.lean)。

2. **所有前缀。** 每块选定全部形状参数后，取任意 $0\le k\le m$。首坐标和共同对数项引起的协方差随 $k$ 线性变化，共同项的方差随 $k^2$ 变化。由 $\sum_{i<k}(2i+1)=k^2$ 两项同时消去，前 $k+1$ 个坐标的方差正好为 $(k+1)\beta$。包括单独的块首和整个块。见 [Z7N.calibrated](Z7NResult.lean)。

3. **单一过程。** 独立拼接长度 $2^{2^{j+1}}$ 的块，早期块在第 $j$ 个块端的标准化贡献二阶趋零。共同潜变量与 Gamma 噪声的极限卷积由 [Z7N.weak](Z7NLimit.lean) 给出。所有连续线性满射的像均有对数凹密度，任意有限坐标投影也有相应结论。

4. **极限非高斯。** [Z7N.normalized_limit](Z7DLimit.lean) 对具体极限律独立计算方差和三阶矩，避免从弱收敛推断矩收敛。[Z7N.exact_process](Z7NResult.lean) 在同一条结论中给出全前缀等式、严格递增子序列、弱收敛、方差一、正三阶矩和排除所有一维高斯律。这里没有平稳性要求，没有断言全序列收敛到这个非高斯律。

## 检查范围

第 7.1 条所述阈值和原始反例的文献归属保留在主文中。第 7.3 条继续使用 Kravatskiy 的提升收缩和截断指数族。以上核对针对数学结论和证明，不作文献优先权认证。

[第 14 批编译](logs/build-section7.log)复用了原工程的依赖并重新编译 37 个新增模块及总入口。[公理审计](logs/section7-audit.log)覆盖新增模块的安全声明并逐项列出 192 条公开命题的依赖。[第 14 批内核重放](logs/proof-replay14.log)从旧模块和 mathlib 出发重新检查新增声明。本次复核已重新执行第 14 批审计及重放。原工程前 13 批沿用相同源码的存档记录。[复现命令](README.md)包含从完整源码开始构建的步骤。

Lean 检查的是定义和形式命题。正文与形式命题的对应、证明中的替代推导、参考文献和排版另行核对。
