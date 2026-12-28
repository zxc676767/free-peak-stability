# 证明入口与行号

以下 215 项逐一执行了公理检查。表内行号对应归档源码。其余公开命题见 [Index.tsv](Index.tsv)，完整类型见 [Lean 输出](logs/statements.log)，定义见 [Definitions](logs/definitions.log)。

[第二十篇](Tents.pdf) 给出匹配上界，及尚有几何假设的全局归约。与 [Scope.md](Scope.md) 对照使用。此前工作见[上一版入口](Prior.md)。

## 任意标记多面体的真实距离、精确预算与最优拟合极限

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDW.distance` | [BDWDistance.lean](BDWDistance.lean) | 17 |
| `Planar.BDW.budget` | [BDWBudget.lean](BDWBudget.lean) | 14 |
| `Planar.BDW.cluster` | [BDWCluster.lean](BDWCluster.lean) | 17 |
| `Planar.BDW.upper` | [BDWUpper.lean](BDWUpper.lean) | 20 |
| `Planar.BDW.geometry` | [BDWBase.lean](BDWBase.lean) | 19 |
| `Planar.BDW.compact` | [BDWBase.lean](BDWBase.lean) | 24 |
| `Planar.BDW.solid` | [BDWBase.lean](BDWBase.lean) | 29 |
| `Planar.BDW.heights` | [BDWBase.lean](BDWBase.lean) | 36 |
| `Planar.BDW.row` | [BDWBase.lean](BDWBase.lean) | 40 |
| `Planar.BDW.enlarge` | [BDWBase.lean](BDWBase.lean) | 44 |
| `Planar.BDW.layer` | [BDWMeasure.lean](BDWMeasure.lean) | 13 |
| `Planar.BDW.cover` | [BDWMeasure.lean](BDWMeasure.lean) | 20 |
| `Planar.BDW.meet` | [BDWMeasure.lean](BDWMeasure.lean) | 26 |
| `Planar.BDW.single_disjoint` | [BDWMeasure.lean](BDWMeasure.lean) | 35 |
| `Planar.BDW.first` | [BDWFirst.lean](BDWFirst.lean) | 14 |
| `Planar.BDW.subtract` | [BDWFirst.lean](BDWFirst.lean) | 25 |
| `Planar.BDW.sandwich` | [BDWInput.lean](BDWInput.lean) | 15 |
| `Planar.BDW.side` | [BDWInput.lean](BDWInput.lean) | 48 |
| `Planar.BDW.defect` | [BDWDefect.lean](BDWDefect.lean) | 13 |
| `Planar.BDW.narrow_compact` | [BDWNarrow.lean](BDWNarrow.lean) | 24 |
| `Planar.BDW.squeeze_row` | [BDWNarrow.lean](BDWNarrow.lean) | 34 |
| `Planar.BDW.rays'` | [BDWNarrow.lean](BDWNarrow.lean) | 42 |
| `Planar.BDW.sector` | [BDWSector.lean](BDWSector.lean) | 15 |
| `Planar.BDW.amount_zero` | [BDWAmount.lean](BDWAmount.lean) | 22 |
| `Planar.BDW.narrow_limit` | [BDWAmount.lean](BDWAmount.lean) | 36 |
| `Planar.BDW.amount_cont` | [BDWAmount.lean](BDWAmount.lean) | 52 |
| `Planar.BDW.apart` | [BDWPack.lean](BDWPack.lean) | 14 |
| `Planar.BDW.packing` | [BDWPack.lean](BDWPack.lean) | 29 |
| `Planar.BDW.tight` | [BDWExcess.lean](BDWExcess.lean) | 15 |
| `Planar.BDW.excess` | [BDWExcess.lean](BDWExcess.lean) | 20 |
| `Planar.BDW.overlap` | [BDWOverlap.lean](BDWOverlap.lean) | 14 |
| `Planar.BDW.fan_first` | [BDWOverlap.lean](BDWOverlap.lean) | 31 |
| `Planar.BDW.directed` | [BDWDirected.lean](BDWDirected.lean) | 13 |
| `Planar.BDW.level_limit` | [BDWLevel.lean](BDWLevel.lean) | 18 |
| `Planar.BDW.majorant` | [BDWMajor.lean](BDWMajor.lean) | 17 |

## 正性、精确预算族、统一抽取与有条件的全局结论

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDZ.family` | [BDZFamily.lean](BDZFamily.lean) | 12 |
| `Planar.BDZ.extraction` | [BDZResult.lean](BDZResult.lean) | 15 |
| `Planar.BDZ.reduction` | [BDZResult.lean](BDZResult.lean) | 27 |
| `Planar.BDZ.extremal_iff` | [BDZCriterion.lean](BDZCriterion.lean) | 28 |
| `Planar.BDZ.transfer` | [BDZTransfer.lean](BDZTransfer.lean) | 10 |
| `Planar.BDZ.price` | [BDZModel.lean](BDZModel.lean) | 33 |
| `Planar.BDZ.absorb` | [BDZAbsorb.lean](BDZAbsorb.lean) | 10 |
| `Planar.BDZ.model_le` | [BDZClose.lean](BDZClose.lean) | 13 |
| `Planar.BDZ.close` | [BDZClose.lean](BDZClose.lean) | 22 |
| `Planar.BDZ.criterion` | [BDZCriterion.lean](BDZCriterion.lean) | 13 |
| `Planar.BDZ.cut_facets` | [BDZCut.lean](BDZCut.lean) | 13 |
| `Planar.BDZ.mismatch` | [BDZCut.lean](BDZCut.lean) | 31 |
| `Planar.BDZ.positive` | [BDZPositive.lean](BDZPositive.lean) | 11 |
| `Planar.BDZ.actual` | [BDZActual.lean](BDZActual.lean) | 18 |

## 多面体常数与零能量情形

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDP.least` | [BDPResult.lean](BDPResult.lean) | 41 |
| `Planar.BDP.bound` | [BDPResult.lean](BDPResult.lean) | 13 |
| `Planar.BDP.zero_fit` | [BDPZero.lean](BDPZero.lean) | 34 |
| `Planar.BDP.mem` | [BDPRates.lean](BDPRates.lean) | 22 |
| `Planar.BDP.bounded` | [BDPRates.lean](BDPRates.lean) | 28 |
| `Planar.BDP.nonneg` | [BDPRates.lean](BDPRates.lean) | 34 |
| `Planar.BDP.le_lower` | [BDPRates.lean](BDPRates.lean) | 37 |
| `Planar.BDP.bounds` | [BDPRates.lean](BDPRates.lean) | 40 |
| `Planar.BDP.rate_le` | [BDPRates.lean](BDPRates.lean) | 43 |
| `Planar.BDP.rate` | [BDPRates.lean](BDPRates.lean) | 46 |
| `Planar.BDP.approach` | [BDPRates.lean](BDPRates.lean) | 52 |
| `Planar.BDP.zero` | [BDPZero.lean](BDPZero.lean) | 14 |
| `Planar.BDP.certificate` | [BDPResult.lean](BDPResult.lean) | 23 |

## 真实接触标记、归一化能量和法向读数

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDN.aligned` | [BDNResult.lean](BDNResult.lean) | 41 |
| `Planar.BDN.select` | [BDNSelect.lean](BDNSelect.lean) | 13 |
| `Planar.BDN.accuracy` | [BDNSelect.lean](BDNSelect.lean) | 42 |
| `Planar.BDN.member` | [BDNHull.lean](BDNHull.lean) | 12 |
| `Planar.BDN.hull` | [BDNHull.lean](BDNHull.lean) | 36 |
| `Planar.BDN.exposed` | [BDNHull.lean](BDNHull.lean) | 45 |
| `Planar.BDN.gauge_order` | [BDNDetect.lean](BDNDetect.lean) | 10 |
| `Planar.BDN.old` | [BDNDetect.lean](BDNDetect.lean) | 18 |
| `Planar.BDN.kept` | [BDNDetect.lean](BDNDetect.lean) | 34 |
| `Planar.BDN.detect` | [BDNDetect.lean](BDNDetect.lean) | 48 |
| `Planar.BDN.mask` | [BDNDetect.lean](BDNDetect.lean) | 62 |
| `Planar.BDN.artificial_meas` | [BDNMark.lean](BDNMark.lean) | 15 |
| `Planar.BDN.threshold` | [BDNMark.lean](BDNMark.lean) | 23 |
| `Planar.BDN.scalar` | [BDNMark.lean](BDNMark.lean) | 29 |
| `Planar.BDN.matching` | [BDNMark.lean](BDNMark.lean) | 56 |
| `Planar.BDN.poly` | [BDNPoly.lean](BDNPoly.lean) | 14 |
| `Planar.BDN.Coupled.solid` | [BDNPair.lean](BDNPair.lean) | 21 |
| `Planar.BDN.Coupled.origin` | [BDNPair.lean](BDNPair.lean) | 25 |
| `Planar.BDN.mem` | [BDNPair.lean](BDNPair.lean) | 29 |
| `Planar.BDN.Coupled.poly` | [BDNPair.lean](BDNPair.lean) | 32 |
| `Planar.BDN.Coupled.normals` | [BDNPair.lean](BDNPair.lean) | 36 |
| `Planar.BDN.extract` | [BDNPair.lean](BDNPair.lean) | 42 |
| `Planar.BDN.subsequence` | [BDNPair.lean](BDNPair.lean) | 56 |
| `Planar.BDN.scale_segment` | [BDNScale.lean](BDNScale.lean) | 14 |
| `Planar.BDN.scale_path` | [BDNScale.lean](BDNScale.lean) | 24 |
| `Planar.BDN.scale_energy` | [BDNScale.lean](BDNScale.lean) | 31 |
| `Planar.BDN.scale_Q` | [BDNScale.lean](BDNScale.lean) | 40 |
| `Planar.BDN.scale_error` | [BDNScale.lean](BDNScale.lean) | 53 |
| `Planar.BDN.normalized` | [BDNRecovery.lean](BDNRecovery.lean) | 24 |
| `Planar.BDN.recovery` | [BDNResult.lean](BDNResult.lean) | 28 |

## 移面的一阶变化与极小元的真面

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDI.minimizer` | [BDIResult.lean](BDIResult.lean) | 42 |
| `Planar.BDI.proper` | [BDIBase.lean](BDIBase.lean) | 15 |
| `Planar.BDI.slope` | [BDIBase.lean](BDIBase.lean) | 30 |
| `Planar.BDI.redundant` | [BDIBase.lean](BDIBase.lean) | 40 |
| `Planar.BDI.derivative` | [BDIDeriv.lean](BDIDeriv.lean) | 13 |
| `Planar.BDI.inactive` | [BDIDeriv.lean](BDIDeriv.lean) | 26 |
| `Planar.BDI.radius_slope` | [BDIDeriv.lean](BDIDeriv.lean) | 33 |
| `Planar.BDI.optimal_le` | [BDIResult.lean](BDIResult.lean) | 12 |
| `Planar.BDI.station` | [BDIResult.lean](BDIResult.lean) | 25 |

## 离散面积问题的体积极值与解

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDK.solve` | [BDKResult.lean](BDKResult.lean) | 75 |
| `Planar.BDK.proper` | [BDKCont.lean](BDKCont.lean) | 12 |
| `Planar.BDK.cont` | [BDKCont.lean](BDKCont.lean) | 20 |
| `Planar.BDK.compact` | [BDKSimplex.lean](BDKSimplex.lean) | 15 |
| `Planar.BDK.bill_scale` | [BDKSimplex.lean](BDKSimplex.lean) | 31 |
| `Planar.BDK.bill_off` | [BDKSimplex.lean](BDKSimplex.lean) | 35 |
| `Planar.BDK.feasible` | [BDKSimplex.lean](BDKSimplex.lean) | 39 |
| `Planar.BDK.vol_scale` | [BDKSimplex.lean](BDKSimplex.lean) | 46 |
| `Planar.BDK.largest` | [BDKMax.lean](BDKMax.lean) | 12 |
| `Planar.BDK.optimal` | [BDKMax.lean](BDKMax.lean) | 31 |
| `Planar.BDK.exists_min` | [BDKResult.lean](BDKResult.lean) | 12 |
| `Planar.BDK.strict` | [BDKResult.lean](BDKResult.lean) | 55 |

## 人工标记下的有限对偶

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDY.dual` | [BDYResult.lean](BDYResult.lean) | 14 |
| `Planar.BDY.genuine` | [BDYBase.lean](BDYBase.lean) | 21 |
| `Planar.BDY.true_value` | [BDYBase.lean](BDYBase.lean) | 23 |
| `Planar.BDY.abs_bound` | [BDYBase.lean](BDYBase.lean) | 27 |
| `Planar.BDY.bound` | [BDYBase.lean](BDYBase.lean) | 36 |
| `Planar.BDY.bound_inf` | [BDYBase.lean](BDYBase.lean) | 49 |
| `Planar.BDY.inf_le` | [BDYBase.lean](BDYBase.lean) | 53 |
| `Planar.BDY.maximum` | [BDYResult.lean](BDYResult.lean) | 35 |
| `Planar.BDY.attained` | [BDYResult.lean](BDYResult.lean) | 43 |
| `Planar.BDY.certificate_center` | [BDYCenter.lean](BDYCenter.lean) | 15 |
| `Planar.BDY.center` | [BDYCenter.lean](BDYCenter.lean) | 23 |

## 混合面积估计的有限求和部分

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDR.pairing` | [BDRPairing.lean](BDRPairing.lean) | 8 |
| `Planar.BDR.fraction` | [BDRBase.lean](BDRBase.lean) | 9 |
| `Planar.BDR.centered` | [BDRBase.lean](BDRBase.lean) | 22 |
| `Planar.BDR.residual` | [BDRResidual.lean](BDRResidual.lean) | 10 |

## 任意符号的峰高漂移与归一化

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDD.shell_pos` | [BDDBase.lean](BDDBase.lean) | 16 |
| `Planar.BDD.shell_nonpos` | [BDDBase.lean](BDDBase.lean) | 19 |
| `Planar.BDD.pos_nonneg` | [BDDBase.lean](BDDBase.lean) | 28 |
| `Planar.BDD.neg_nonneg` | [BDDBase.lean](BDDBase.lean) | 32 |
| `Planar.BDD.radius` | [BDDTrial.lean](BDDTrial.lean) | 11 |
| `Planar.BDD.trial` | [BDDTrial.lean](BDDTrial.lean) | 21 |
| `Planar.BDD.overhang` | [BDDTrial.lean](BDDTrial.lean) | 33 |
| `Planar.BDD.gauge` | [BDDGauge.lean](BDDGauge.lean) | 15 |
| `Planar.BDD.point` | [BDDPoint.lean](BDDPoint.lean) | 13 |
| `Planar.BDD.small` | [BDDPoint.lean](BDDPoint.lean) | 37 |
| `Planar.BDD.upper_max` | [BDDResult.lean](BDDResult.lean) | 14 |
| `Planar.BDD.upper` | [BDDResult.lean](BDDResult.lean) | 40 |
| `Planar.BDD.upper_pred` | [BDDResult.lean](BDDResult.lean) | 56 |

## 接触面位移与两个方向的积分平衡

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDS.Pay.congr` | [BDSNorm.lean](BDSNorm.lean) | 19 |
| `Planar.BDS.Pay.scale` | [BDSNorm.lean](BDSNorm.lean) | 26 |
| `Planar.BDS.Pay.add` | [BDSNorm.lean](BDSNorm.lean) | 33 |
| `Planar.BDS.Pay.sub` | [BDSNorm.lean](BDSNorm.lean) | 42 |
| `Planar.BDS.split` | [BDSNorm.lean](BDSNorm.lean) | 46 |
| `Planar.BDS.total` | [BDSNorm.lean](BDSNorm.lean) | 53 |
| `Planar.BDS.plain_fee` | [BDSScalar.lean](BDSScalar.lean) | 10 |
| `Planar.BDS.star_fee` | [BDSScalar.lean](BDSScalar.lean) | 18 |
| `Planar.BDS.first` | [BDSScalar.lean](BDSScalar.lean) | 26 |
| `Planar.BDS.constant` | [BDSScalar.lean](BDSScalar.lean) | 30 |
| `Planar.BDS.forward` | [BDSDrift.lean](BDSDrift.lean) | 17 |
| `Planar.BDS.inward` | [BDSDrift.lean](BDSDrift.lean) | 23 |
| `Planar.BDS.touching` | [BDSDrift.lean](BDSDrift.lean) | 30 |
| `Planar.BDS.adjusted` | [BDSDrift.lean](BDSDrift.lean) | 37 |
| `Planar.BDS.difference` | [BDSCone.lean](BDSCone.lean) | 9 |
| `Planar.BDS.ordinary_sum` | [BDSCone.lean](BDSCone.lean) | 18 |
| `Planar.BDS.cap_power` | [BDSCone.lean](BDSCone.lean) | 27 |
| `Planar.BDS.contact_sum` | [BDSCone.lean](BDSCone.lean) | 34 |
| `Planar.BDS.signed` | [BDSRows.lean](BDSRows.lean) | 14 |
| `Planar.BDS.absolute` | [BDSRows.lean](BDSRows.lean) | 23 |
| `Planar.BDS.balanced` | [BDSBalance.lean](BDSBalance.lean) | 12 |
| `Planar.BDS.normalized` | [BDSBalance.lean](BDSBalance.lean) | 33 |
| `Planar.BDS.integrals` | [BDSResult.lean](BDSResult.lean) | 13 |
| `Planar.BDS.certificate` | [BDSResult.lean](BDSResult.lean) | 31 |
| `Planar.BDS.choose` | [BDSResult.lean](BDSResult.lean) | 48 |

## 截锥的体积与移动基面极限

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDF.chart_eq` | [BDFArea.lean](BDFArea.lean) | 19 |
| `Planar.BDF.area_limit` | [BDFArea.lean](BDFArea.lean) | 31 |
| `Planar.BDF.compact_moving` | [BDFArea.lean](BDFArea.lean) | 41 |
| `Planar.BDF.convex_moving` | [BDFArea.lean](BDFArea.lean) | 46 |
| `Planar.BDF.nonempty_moving` | [BDFArea.lean](BDFArea.lean) | 53 |
| `Planar.BDF.coordinate` | [BDFSlice.lean](BDFSlice.lean) | 16 |
| `Planar.BDF.band_compact` | [BDFSlice.lean](BDFSlice.lean) | 23 |
| `Planar.BDF.band_slice` | [BDFSlice.lean](BDFSlice.lean) | 27 |
| `Planar.BDF.radial` | [BDFSlice.lean](BDFSlice.lean) | 53 |
| `Planar.BDF.moment` | [BDFBand.lean](BDFBand.lean) | 18 |
| `Planar.BDF.band_formula` | [BDFBand.lean](BDFBand.lean) | 35 |
| `Planar.BDF.band_limit` | [BDFBand.lean](BDFBand.lean) | 44 |
| `Planar.BDF.cone_eq` | [BDFResult.lean](BDFResult.lean) | 14 |
| `Planar.BDF.cone_compact` | [BDFResult.lean](BDFResult.lean) | 18 |
| `Planar.BDF.ratio_mem` | [BDFResult.lean](BDFResult.lean) | 30 |
| `Planar.BDF.full_limit` | [BDFResult.lean](BDFResult.lean) | 41 |
| `Planar.BDF.cut_eq` | [BDFResult.lean](BDFResult.lean) | 55 |
| `Planar.BDF.cut_limit` | [BDFResult.lean](BDFResult.lean) | 69 |

## 可见锥覆盖与截面上界

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDO.visible` | [BDOCover.lean](BDOCover.lean) | 15 |
| `Planar.BDO.negative_iff` | [BDOCover.lean](BDOCover.lean) | 53 |
| `Planar.BDO.cover` | [BDOCover.lean](BDOCover.lean) | 68 |
| `Planar.BDO.compact_cap` | [BDOLimit.lean](BDOLimit.lean) | 12 |
| `Planar.BDO.cap_limit` | [BDOLimit.lean](BDOLimit.lean) | 21 |
| `Planar.BDO.limit` | [BDOLimit.lean](BDOLimit.lean) | 32 |
| `Planar.BDO.bound` | [BDOResult.lean](BDOResult.lean) | 16 |

## 单向体积差的换元

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDH.cancel` | [BDHBase.lean](BDHBase.lean) | 12 |
| `Planar.BDH.directed_triangle` | [BDHBase.lean](BDHBase.lean) | 19 |
| `Planar.BDH.stability` | [BDHBase.lean](BDHBase.lean) | 31 |
| `Planar.BDH.replace` | [BDHBase.lean](BDHBase.lean) | 45 |
| `Planar.BDH.transfer` | [BDHResult.lean](BDHResult.lean) | 14 |

## 全高度控制

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDM.enclose` | [BDMCover.lean](BDMCover.lean) | 13 |
| `Planar.BDM.cover` | [BDMCover.lean](BDMCover.lean) | 33 |
| `Planar.BDM.include_shell` | [BDMCover.lean](BDMCover.lean) | 46 |
| `Planar.BDM.lower_volume` | [BDMCover.lean](BDMCover.lean) | 59 |
| `Planar.BDM.powers` | [BDMPower.lean](BDMPower.lean) | 10 |
| `Planar.BDM.compact_shell` | [BDMPower.lean](BDMPower.lean) | 27 |
| `Planar.BDM.volume_shell` | [BDMPower.lean](BDMPower.lean) | 35 |
| `Planar.BDM.compare_shell` | [BDMPower.lean](BDMPower.lean) | 42 |
| `Planar.BDM.uniform` | [BDMUniform.lean](BDMUniform.lean) | 13 |
| `Planar.BDM.dominate` | [BDMResult.lean](BDMResult.lean) | 12 |

## 真实输入与移动平面的对称差估计

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDT.cancel` | [BDTScale.lean](BDTScale.lean) | 18 |
| `Planar.BDT.scale_add` | [BDTScale.lean](BDTScale.lean) | 23 |
| `Planar.BDT.scale_wall` | [BDTScale.lean](BDTScale.lean) | 38 |
| `Planar.BDT.identity` | [BDTScale.lean](BDTScale.lean) | 55 |
| `Planar.BDT.trap` | [BDTStable.lean](BDTStable.lean) | 14 |
| `Planar.BDT.stable` | [BDTStable.lean](BDTStable.lean) | 26 |
| `Planar.BDT.input_defect` | [BDTResult.lean](BDTResult.lean) | 13 |
| `Planar.BDT.approx` | [BDTResult.lean](BDTResult.lean) | 39 |

## 比较体体积控制

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BDX.valid` | [BDXResult.lean](BDXResult.lean) | 13 |
