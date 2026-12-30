# 第 8 节的正文与 Lean 对照

逐项核对[主文源码](Manuscript.tex)第 8 节的八个编号结果及节末算例。下表省略命名空间 `Planar`。[密度与坐标](Coordinates.lean)中负幂只在正集积分。[平面剖面](Profiles.lean)取 $q=1+(1-\alpha)/s$，[第二约束](RadiusAux.lean)为 $H=m_*(q)-m_*(q+1)$。[行列式](Delta.lean)取 $\Delta=P'^2-PP''$，故 $\Delta<0$ 对应正对数曲率。

| 编号 | 已核对的范围和边界 | Lean 入口 |
|---|---|---|
| 定理 8.1 | 每个有限 $s>0$ 和每个 $n\ge3$ 均有连续、偶、紧支撑的反例。同一族满足三点检验及 $1+19s/20\le\alpha<1+s$ 上的严格正曲率。另一个结论先固定 $1<\alpha<1+s$，再对充分大的每个维数选取平台参数。 | [Geometry.higher_failure](Counterexample.lean) · [functional_ratio](DensityLift.lean) · [Cap.prescribed](CapSign.lean) |
| 命题 8.2 | 一、二维在整个 $\alpha<1+s$ 区间对数凹，最低反例维数为三。$0<q\le1$ 时二维最小值为 $qr^3+(q^2+(1-q)^2)r^4/4$，等号恰为 $D(t)=1-(1-r)t$，在一个 $q$ 处取等即在全段取等。$r<1$ 允许规范函数中心在边界，$r=1$ 为均匀律。$1\le\alpha<1+s$ 的对数曲率仅在 $r=0$ 时为零。 | [classification](Classification.lean) · [least_dimension](LeastDimension.lean) · [density_minimum85](DensityExtrema.lean) · [equality85、equality85_uniform、propagate85](DensityEquality.lean) · [LF_second_zero_iff、LF_affine](PlaneCurvature.lean) |
| 注记 8.3 | $\kappa=1/3$ 的 Mellin 反例含端点跳项 $c^3$，正性区间下端为 $-1$。中心指数矩上界在 $\alpha<1+s$ 成立，等号当且仅当 $\alpha=0$ 或 $m=\mu$。区间的最优性对全体密度统一而言。 | [MellinCap.remark83](MellinCap.lean) · [Density.remark83_full](Section8Closure.lean) |
| 命题 8.4 | 任意 $[0,1]$ 上的律和 $q>0$ 均满足 $W\ge(q/\xi_q)^2H^2$，包括 $\xi_1=e^{-1}$。$H=0$ 恰为端点律。$H>0$ 时等号恰为严格分布函数 $z(t)=\Pr(A<t)=\lambda(1-\xi_q/t)_+$，$0<\lambda\le1/(1-\xi_q)$，允许剩余质量集中在 $t=1$。平面类也达到最优系数。 | [exact_gap、aux_sharp、aux_equality、best_constant](Sharp.lean) · [density_best_constant86](DensityExtrema.lean) · [equality86](DensityEquality.lean) |
| 引理 8.5 | $q>0$，$0<b<1$。两项加权矩均为零，前段 $Z$ 单调不减，后段 $tZ$ 凸延拓至端点且末值非正。前缀均值在全段凸即得非正积分。严格性只需均值在 $(b,1)$ 严格凸且 $Z$ 不恒为零。 | [Compare.lemma85](GeneralLemma.lean) |
| 定理 8.6 | 固定可行的 $(r,H)$ 和 $0<q\le1$。$H=0$ 回到仿射情形。$H>0$ 时结点 $b$ 唯一，固定剖面参数求导，$D_+$ 同时使 $\Delta$ 最小、$W$ 最大，并给出严格改进。最优剖面唯一。全部实现密度由两段层集给出，含 $p=0$ 时 $B=C$，还须 $(1-b)C+b\{y\}\subseteq B$。 | [zero_density_iff、stronger88、theorem86](Theorem86.lean) · [shape_jet、sharp_model_comparison](Delta.lean) · [paper_family_iff、paper_family_optimal](PaperFamily.lean) |
| 命题 8.7 | $q>0$。$H>0$ 时 $qH<1-r$，结点 $a$ 唯一，$\lambda=(1-r)/(\rho h_a)$ 满足 $\lambda(1-a)\le1$。$W$ 的最小值为 $\pi(z_-^2)-(1-r)^2$，等号恰为 $D_-$，规范函数中心允许在边界。$H=0$ 只得仿射剖面和 $W=0$。 | [MinCandidate.gap、Geometry.proposition87](Minus87.lean) · [minus_family_iff、minus_zero](MinusGauges.lean) |
| 推论 8.8 | $q>0$，$0<r<1$ 时最小商的结点为 $\min(y,\xi_q)$。恰在 $r\ge\xi_q/[q(1-\xi_q)]$ 时系数为 $C_q$。等号包括仿射剖面和该结点的单折线剖面。$r=0,1$ 分别处理，均有 $H=W=0$。 | [corollary88、fixed_iff、fixed_ends](FixedDensity.lean) · [ratioC_unique](FixedDerivative.lean) · [ratioC_threshold](FixedPoint.lean) |

独立有理数复算得到，三维 $c=1/2$ 时 $p=-19/20$ 处 $PP''-P'^2=62477/368640000$，三点检验的整数差为 $2327587\cdot2375489-2351416^2=109987$。升维积分引入的分母与新增的归一化因子相消。[节末算例](Delta.lean)在 $q=r=1/2$、$H=1/4$ 时给出 $W_-=1/3<3/8=W_+$ 且 $\Delta_->\Delta_+$，与两个极值方向一致。

节末借助 Cornilly、Rüschendorf 和 Vanduffel 的结果重推标量极值属于文献比较。Lean 对命题 8.4、8.7 使用直接余量证明。该替代推导与文献优先权均不在内核验证范围内。
