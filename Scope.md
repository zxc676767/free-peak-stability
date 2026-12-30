# 已验证的命题和适用范围

## 从任意序列到真实模量

[FP.dist 和 FP.modulus](FPBase.lean) 分别使用下确界和上确界。[ND.Law](NDLaw.lean) 包含正、零、负 s 的密度条件。比较律满足相同的条件及 BL.mean g = Center.mu n s。总变差按 L¹ 距离的一半计算。维数和凹性假设为 n = m+2，1+ns > 0。

[BEZ.global](BEZGlobal.lean) 调用 [BDZ.criterion](BDZCriterion.lean)。后者原先保留测试列存在性假设。现在 [BDN.aligned](BDNResult.lean) 对齐恢复多面体和接触条件，[BER.tests](BERTests.lean) 对每一列此类数据构造测试列，[BEY.forget](BEYBase.lean) 给出旧接口所需的全部结论。这里没有假设极限峰点在内部，也没有要求原输入是多面体密度。零点在内部是径向坐标的选取，与峰点 p 的位置无关。

## 本轮三处关键衔接

1. [BEM.derivative](BEMMixed.lean) 对固定正步长列识别混合导数。[BEM.atoms](BEMAtoms.lean) 借助同一法向表和截面导数给出几何表示。旧法向用 h_A = 1 归一化，新法向在旧表上的质量为零。[BEN.pairing](BENPair.lean) 允许旧质量为零，不对这些行取比值。[BEM.cauchy](BEMCauchy.lean) 允许测试能量为零。
2. [BEO.Flow.uniform](BEOUniform.lean) 在有界拟合参数集上控制积分差。[BEO.Flow.minimizers](BEOCompact.lean) 把极小元限制在公共有界集。[BEP.pair](BEPResult.lean) 在一个固定的内部价格参数上证明恢复积分最小值收敛，另对直径有界的测试体一致控制两张标记表的最小值之差。[BEQ.choose_scale](BEQBridge.lean) 先选步长，再由 [BEA.sequence](BEAResult.lean) 构造扰动体，避免步长依赖待求的测试体。
3. [BER.self_test](BERSelf.lean) 的余项含有未知能量差。它与真实价格界共同给出有界性。[BER.tail_test](BERTail.lean) 在固定截断 k 下估计尾部配对，[BEU.tests](BEUResult.lean) 控制截断能量的上界。实际截断能量无须收敛。[BER.limit](BERLimit.lean) 先对序列指标取极限，再令 k 趋于无穷。[BER.join](BERTests.lean) 将这些结果接入 [BDZ.transfer](BDZTransfer.lean)。

## 等号与形状

[BEK.Frame](BEKBase.lean) 规定了一个可用框架。比较律的代价要实现极限模型的预测值，定义中没有预设该比较律相对于全部比较律最优。与真实距离的差在一阶消失是取等条件之一。使用子列量词可以处理整列几何形状不收敛的情形。

[BEZ.LimitShape](BEZResult.lean) 使用两个固定正高度的单位体积层集，两者使用同一列保体积线性变换和同一列平移。平移向量的极限记录标记。[BEG.necessary](BEGNecessary.lean) 从给定的归一化出发保留极限凸体和标记。[BEY.local_bound](BEYLocal.lean) 将全局证明局部化到指定形状的任意邻域。[BEJ.Shape](BEJShape.lean) 只要求基体与标记收敛，辅助测试多面体无需收敛。反向的 [BEL.realize](BELResult.lean) 构造出实际概率密度，逐个正高度归一化后层集趋于指定凸体，且整个峰集趋于指定标记。形状定理对体积为一且原点为内点的 K 陈述。

## 有限法向化简

固定基体 A 的全部面法向 ℓᵢ。取 X♯ 为半空间 ℓᵢ ≤ h_X(ℓᵢ) 的交。由于 X ⊆ X♯，每个指定读数都保持不变，个别约束可以不再对应 X♯ 的真面。体积多项式 |A+tX♯|−|A+tX| 在 t ≥ 0 时非负，常数项和一次项均为零，所以二次项非负。由此得到 Q_A(X♯) ≤ Q_A(X)。若原比值为正，新能量为零会与 [BDP.zero](BDPZero.lean) 矛盾。这证明了 [BEJ.envelope_gain](BEJEnvelope.lean)。沿逼近最优常数的序列去掉有限个非正项，再逐项替换即可保留原标记极限。

## 复核边界

- Lean 验证的是形式命题的证明。正文到形式命题的语义对应需对照定义和定理签名复核。索引中的定理条数不等于独立数学结果的数量。
- [ProofAudit.lean](ProofAudit.lean) 检查所有列出的项目模块中安全声明的传递公理依赖，并要求每个定理均被覆盖。[EnvelopeAudit.lean](EnvelopeAudit.lean) 用同一标准检查最后加入的固定法向化简。两个审计分区合计覆盖前 3,043 个证明模块，后续第 7 节及锐常数工程分别有独立的审计程序。内核重放按批次进行，全部批次均从本次构建产物重新核验，详见[全量记录](Fresh.md)。
- 稿件证明的是 ε 趋零时的首项系数。没有声称对任意正 ε 都有同一个精确有限尺度公式，也没有声称已经解决有限面数取等、闭式求值、文献首创性或期刊录用问题。
- [补稿逐项核对](Extra.md)列出合订本其余 20 篇的 108 个编号条目与独立第 7 节补稿的三项声明。高维早期稿的部分引理带有额外假设。未找到 HPBounds 三个编号结果的同范围 Lean 证明。第 21 篇给出的全局极限使用另一种变分公式。
