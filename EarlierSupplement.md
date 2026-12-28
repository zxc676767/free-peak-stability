# 证明入口与行号

以下 83 项逐一执行了公理检查。表内行号对应归档源码。其余公开命题见 [Index.tsv](Index.tsv)，完整类型见 [Lean 输出](logs/statements.log)，定义见 [Definitions](logs/definitions.log)。

[第十九篇](Cones.pdf) 证明任意多面体上多个接触面的同时下界与有限维模型的最优化定理。前十八篇结论见[上一版入口](Prior.md)。

## 多面体的真实总变差下界、严格间隙与峰点紧性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCW.distance` | [BCWDistance.lean](BCWDistance.lean) | 30 |
| `Planar.BCW.survival` | [BCWSurvival.lean](BCWSurvival.lean) | 18 |
| `Planar.BCW.global` | [BCWDistance.lean](BCWDistance.lean) | 40 |
| `Planar.BCW.certificate` | [BCWDistance.lean](BCWDistance.lean) | 47 |
| `Planar.BCW.cluster` | [BCWCluster.lean](BCWCluster.lean) | 18 |
| `Planar.BCW.facets_exist` | [BCWFrame.lean](BCWFrame.lean) | 27 |
| `Planar.BCW.full` | [BCWFull.lean](BCWFull.lean) | 18 |
| `Planar.BCW.envelope` | [BCWInf.lean](BCWInf.lean) | 22 |
| `Planar.BCW.infimum` | [BCWInf.lean](BCWInf.lean) | 35 |
| `Planar.BCW.patches` | [BCWPatches.lean](BCWPatches.lean) | 20 |
| `Planar.BCW.fan_compact` | [BCWFan.lean](BCWFan.lean) | 41 |
| `Planar.BCW.radial` | [BCWFlat.lean](BCWFlat.lean) | 58 |
| `Planar.BCW.away` | [BCWAway.lean](BCWAway.lean) | 10 |
| `Planar.BCW.near` | [BCWTip.lean](BCWTip.lean) | 12 |
| `Planar.BCW.route` | [BCWRoute.lean](BCWRoute.lean) | 12 |
| `Planar.BCW.vanishes` | [BCWError.lean](BCWError.lean) | 29 |
| `Planar.BCW.transfer` | [BCWTransfer.lean](BCWTransfer.lean) | 16 |
| `Planar.BCW.projected` | [BCWProbe.lean](BCWProbe.lean) | 18 |
| `Planar.BCW.separate` | [BCWCells.lean](BCWCells.lean) | 32 |

## 联合最优化、精确取等和渐近取等

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCQ.swap` | [BCQSwap.lean](BCQSwap.lean) | 26 |
| `Planar.BCQ.optimize` | [BCQSolve.lean](BCQSolve.lean) | 12 |
| `Planar.BCQ.ordinary` | [BCQSolve.lean](BCQSolve.lean) | 27 |
| `Planar.BCQ.marked` | [BCQSolve.lean](BCQSolve.lean) | 33 |
| `Planar.BCQ.saddle` | [BCQEqual.lean](BCQEqual.lean) | 12 |
| `Planar.BCQ.unique` | [BCQUnique.lean](BCQUnique.lean) | 12 |
| `Planar.BCQ.classify` | [BCQClassify.lean](BCQClassify.lean) | 14 |
| `Planar.BCQ.asymptotic` | [BCQAsymptotic.lean](BCQAsymptotic.lean) | 13 |
| `Planar.BCQ.same_fit` | [BCQEqual.lean](BCQEqual.lean) | 27 |
| `Planar.BCQ.equal` | [BCQEqual.lean](BCQEqual.lean) | 40 |
| `Planar.BCQ.premium` | [BCQDual.lean](BCQDual.lean) | 41 |
| `Planar.BCQ.dual` | [BCQDual.lean](BCQDual.lean) | 19 |
| `Planar.BCQ.test` | [BCQDual.lean](BCQDual.lean) | 29 |
| `Planar.BCQ.compact` | [BCQCompact.lean](BCQCompact.lean) | 27 |

## 严格间隙的稳健性与零值条件

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCV.robust` | [BCVRobust.lean](BCVRobust.lean) | 24 |
| `Planar.BCV.zero` | [BCVResult.lean](BCVResult.lean) | 30 |

## 线性泛函分离与对偶证书

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCL.bound` | [BCLBase.lean](BCLBase.lean) | 58 |
| `Planar.BCL.dual` | [BCLResult.lean](BCLResult.lean) | 20 |
| `Planar.BCL.maximum` | [BCLResult.lean](BCLResult.lean) | 42 |
| `Planar.BCL.coefficients` | [BCLCost.lean](BCLCost.lean) | 63 |
| `Planar.BCL.support` | [BCLSeparate.lean](BCLSeparate.lean) | 13 |

## 固定检验参数的最小值及严格判据

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCS.attained` | [BCSResult.lean](BCSResult.lean) | 13 |
| `Planar.BCS.exact_difference` | [BCSPremium.lean](BCSPremium.lean) | 17 |
| `Planar.BCS.equality` | [BCSResult.lean](BCSResult.lean) | 40 |
| `Planar.BCS.strict` | [BCSResult.lean](BCSResult.lean) | 55 |
| `Planar.BCS.robust` | [BCSResult.lean](BCSResult.lean) | 68 |

## 逐面非负余量分解

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCR.decomposition` | [BCRResult.lean](BCRResult.lean) | 13 |
| `Planar.BCR.equality` | [BCRResult.lean](BCRResult.lean) | 21 |
| `Planar.BCR.asymptotic` | [BCRResult.lean](BCRResult.lean) | 41 |

## 严格中点凹性与唯一性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCY.game_mid` | [BCYResult.lean](BCYResult.lean) | 13 |
| `Planar.BCY.unique` | [BCYResult.lean](BCYResult.lean) | 36 |

## 价格的导数和驻点

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCJ.support` | [BCJSupport.lean](BCJSupport.lean) | 23 |
| `Planar.BCJ.derivative` | [BCJResult.lean](BCJResult.lean) | 13 |
| `Planar.BCJ.stationary` | [BCJResult.lean](BCJResult.lean) | 30 |

## 近最优序列的标量导数条件

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCK.pointwise` | [BCKResult.lean](BCKResult.lean) | 19 |
| `Planar.BCK.slope_limit` | [BCKResult.lean](BCKResult.lean) | 29 |
| `Planar.BCK.slope_iff` | [BCKResult.lean](BCKResult.lean) | 57 |

## 极小极大交换

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCM.finite_inter` | [BCMResult.lean](BCMResult.lean) | 11 |
| `Planar.BCM.minimax` | [BCMResult.lean](BCMResult.lean) | 41 |
| `Planar.BCM.minimax_concave` | [BCMResult.lean](BCMResult.lean) | 56 |

## 凸性、凹性及连续性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCT.joint` | [BCTResult.lean](BCTResult.lean) | 15 |
| `Planar.BCT.concave` | [BCTResult.lean](BCTResult.lean) | 32 |
| `Planar.BCT.convex` | [BCTResult.lean](BCTResult.lean) | 46 |

## 参数区间端点与极值存在

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCE.endpoints` | [BCEGame.lean](BCEGame.lean) | 22 |
| `Planar.BCE.maximum` | [BCEResult.lean](BCEResult.lean) | 74 |
| `Planar.BCE.maximum_usc` | [BCEResult.lean](BCEResult.lean) | 66 |

## 非冗余表示与法向坐标

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCN.charts` | [BCNCharts.lean](BCNCharts.lean) | 44 |
| `Planar.BCN.irredundant` | [BCNResult.lean](BCNResult.lean) | 32 |

## 权重的正性和坐标无关性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCU.weight` | [BCUResult.lean](BCUResult.lean) | 15 |
| `Planar.BCU.unique` | [BCUResult.lean](BCUResult.lean) | 32 |
| `Planar.BCU.positive` | [BCUPositive.lean](BCUPositive.lean) | 42 |

## 各面检验区域的同时构造

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCF.zone_disjoint` | [BCFBase.lean](BCFBase.lean) | 39 |
| `Planar.BCF.zone_contract` | [BCFZone.lean](BCFZone.lean) | 45 |
| `Planar.BCF.exhaust` | [BCFResult.lean](BCFResult.lean) | 20 |

## 中心截面导数和锥形窗口

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCH.squeeze` | [BCHResult.lean](BCHResult.lean) | 13 |
| `Planar.BCH.derivative` | [BCHResult.lean](BCHResult.lean) | 29 |
| `Planar.BCH.shadow_bound` | [BCHPatch.lean](BCHPatch.lean) | 54 |
| `Planar.BCH.patch_scaled` | [BCHPatch.lean](BCHPatch.lean) | 69 |

## 多面同时积分

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCD.assembly` | [BCDOverlap.lean](BCDOverlap.lean) | 37 |
| `Planar.BCD.actual` | [BCDActual.lean](BCDActual.lean) | 40 |

## 任意位置扰动体的紧性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCP.size` | [BCPSize.lean](BCPSize.lean) | 37 |
| `Planar.BCP.extract` | [BCPExtract.lean](BCPExtract.lean) | 14 |
| `Planar.BCP.compact` | [BCPResult.lean](BCPResult.lean) | 13 |

## 全局下极限与精确预算

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BCG.recover_at` | [BCGResult.lean](BCGResult.lean) | 14 |
