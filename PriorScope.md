# 证明边界与下一步检验

## 已核实的等式

固定 K₀、p、P 后，d 从右趋零。单个比较密度依赖 d，比较类对峰点、峰高以及凸体均无固定要求。下界来自 [BCW.distance](BCWDistance.lean)。[BDW.upper](BDWUpper.lean) 在每一条正零序列上给出匹配上界，[BDW.distance](BDWDistance.lean) 将两者合并为右极限。

1. 取最优拟合 (β,x) 和对应检验参数 c。[BDS.move](BDSBase.lean) 对接触面负余量 R 使用 R/T(b*_c) 作为移面速度。若误用加权分位数斜率，将漏掉凸包补回的体积。
2. [BDW.defect](BDWDefect.lean) 和 [BDT.approx](BDTResult.lean) 证明固定高度下，真实输入与移动半空间交只差 o(d)。这一估计无需逐高度一致。
3. [BDW.packing](BDWPack.lean) 先缩小每个可见面的其他约束，再取两端截短的锥带。以达到最小径向参数的唯一行判别归属。[BDW.excess](BDWExcess.lean) 恢复所有面的一阶体积，[BDW.directed](BDWDirected.lean) 分别计算两个方向的差。
4. [BDW.majorant](BDWMajor.lean) 覆盖全部正高度和试探半径非正的区域。[BDS.choose](BDSResult.lean) 使两侧有向积分都等于 JV∂/2。[BDD.gauge](BDDGauge.lean) 允许峰高向两侧漂移，另外处理高于输入峰值的一小段，归一化后的总变差受较大一侧控制。
5. [BDW.cluster](BDWCluster.lean) 假设比较律与真实下确界的差除以 d 趋于零。它给出拟合参数的收敛子列和最优性。只知道这两个参数趋于最优，不能控制任意比较体的形状误差。

## 三类不同的最优性

- [BCQ.asymptotic](BCQAsymptotic.lean) 是固定有限拟合的渐近等号分类。
- [BDP.C](BDPRates.lean) 是所有固定标记多面体路径的首项系数上确界。它是变分常数，未证明存在某个有限多面体达到它。[BDP.bound](BDPResult.lean) 的乘积形式也适用于 Q=0。[BDZ.family](BDZFamily.lean) 给出逼近它的真实输入族。该结论无需每个多面体的首项误差都在全体多面体上一致。
- [BDZ.extremal_iff](BDZCriterion.lean) 是已抽取框架中的条件性判据。除几何上界外，还要能量预算用尽、该模型达到变分上确界、构造的比较律与真实距离之差相对亏损平方根趋零。第 6 节末的标记形状闭包描述属于待复核的纸面推论，未列出所有极值体。

## 全局证明缺少的几何构造

对照 [BDZResult](BDZResult.lean) 的 reduction，待证目标为给每个允许的 Aligned 框架和 Marked 恢复列构造满足 [Tests](BDZModel.lean) 的数据。下文 j 是逼近序号，k 是截断高度。n 为实际维数，Lean 中 m = n−2。符号 A_j 是原单位体积基体，X_j 为加点后的真实标记多面体，Y_j 为面积扰动体，D_j 为面积扰动尺度。

1. 证明补充稿式 (5.2) 的两个积分最小值极限。用 [BDN.aligned](BDNResult.lean) 的共同射线、能量和迹收敛，与 [BDY.dual](BDYResult.lean) 的人工标记证书对接。必须证明漂移参数一致有界。参数 c 固定于极限问题的内点最大值。新面上的负价格需要真实标记。
2. [BDK.solve](BDKResult.lean) 仅给各面面积与输入权重成比例。要把解放缩到指定面积，再证明直径有界、最佳平移后的支撑差一致趋零。用两种基体对有界测试体的一致误差选取慢趋零的 D_j，确保混合能量的差为 o(D_j²)。不可直接以 X_j 上未截断的原恢复速度代替。
3. 对 A_j+tY_j 识别法向集和一次混合面积导数。要将旧面上的低一维 Brunn–Minkowski 不等式和新面上的非负导数合成 (5.4)。[BDR.pairing](BDRPairing.lean) 已证明给定这些离散数据后配对余项的界。使用支撑为 1 的法向坐标时，面积权重需乘旧支撑值，函数读数需除以旧支撑值。
4. 用扰动自身和截断迹分别测试这一配对。令 a_j 表示 n 倍混合体积与扰动体体积之差除以 D_j²，d_j 为原基体上扰动能量平方根除以 D_j。自测需要证明 n(n−1)d_j² ≤ a_j+e_j(1+a_j)，e_j → 0。[BDZ.absorb](BDZAbsorb.lean) 无需预设 a_j 有界。截断部分需要把 [BBC.truncate](BBCResult.lean) 和混合能量的柯西不等式写成 Tests 最后两行，先对 j 取极限再对 k 取极限。
5. [BDZ.price](BDZModel.lean)、[BDZ.close](BDZClose.lean)、[BDZ.reduction](BDZResult.lean) 的推论已通过 Lean。但这些定理保留了输入假设，公理白名单无法替代对上述存在性的证明。

[中文推导笔记](TransferNotes.md) 保留较长路线及替代估计。第 4.2 节关于零分母的推导可由已验证的 [BDP.zero](BDPZero.lean) 代替。第 8 节的粗估计可省略。笔记中对未完成任务的早期描述，以本页和实际 Lean 定理签名为准。
