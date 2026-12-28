# 证明入口与行号

以下 353 项逐一执行了公理检查。表内行号对应归档源码。其余公开命题见 [Index.tsv](Index.tsv)，完整类型见 [Lean 输出](logs/statements.log)，定义见 [Definitions](logs/definitions.log)。

[第二十一篇](Mixed.pdf) 给出全局变分公式、渐近等号条件及形状分类。与 [Scope.md](Scope.md) 对照使用。此前工作见[上一版入口](Prior.md)。

## 全局极限、最优常数与极值形状双向分类

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEZ.sharp` | [BEZResult.lean](BEZResult.lean) | 48 |
| `Planar.BEZ.global` | [BEZGlobal.lean](BEZGlobal.lean) | 22 |
| `Planar.BEZ.classification` | [BEZResult.lean](BEZResult.lean) | 30 |
| `Planar.BEZ.all_heights` | [BEZResult.lean](BEZResult.lean) | 41 |
| `Planar.BEZ.extremal_iff` | [BEZGlobal.lean](BEZGlobal.lean) | 34 |
| `Planar.BEZ.shape` | [BEZGlobal.lean](BEZGlobal.lean) | 47 |
| `Planar.BEZ.bound` | [BEZGlobal.lean](BEZGlobal.lean) | 29 |
| `Planar.BEZ.aligned` | [BEZGlobal.lean](BEZGlobal.lean) | 16 |
| `Planar.BEZ.chart` | [BEZResult.lean](BEZResult.lean) | 25 |

## 原序列和外部预算的渐近等号条件、最优标记

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEK.criterion` | [BEKResult.lean](BEKResult.lean) | 39 |
| `Planar.BEK.extremal_iff` | [BEKResult.lean](BEKResult.lean) | 22 |
| `Planar.BEK.budget_iff` | [BEKResult.lean](BEKResult.lean) | 76 |
| `Planar.BEK.geometric` | [BEKResult.lean](BEKResult.lean) | 62 |
| `Planar.BEK.of_tests` | [BEKBase.lean](BEKBase.lean) | 19 |
| `Planar.BEK.extract` | [BEKBase.lean](BEKBase.lean) | 47 |
| `Planar.BEK.Frame.best_iff` | [BEKBase.lean](BEKBase.lean) | 53 |
| `Planar.BEK.Frame.energy` | [BEKBase.lean](BEKBase.lean) | 67 |
| `Planar.BEK.Frame.cost_eq` | [BEKBase.lean](BEKBase.lean) | 73 |
| `Planar.BEK.all_of_best` | [BEKSequence.lean](BEKSequence.lean) | 32 |
| `Planar.BEK.AllFrames.refines` | [BEKSequence.lean](BEKSequence.lean) | 37 |
| `Planar.BEK.Refines.best` | [BEKSequence.lean](BEKSequence.lean) | 44 |
| `Planar.BEK.best_iff` | [BEKSequence.lean](BEKSequence.lean) | 53 |
| `Planar.BEK.best_all_iff` | [BEKSequence.lean](BEKSequence.lean) | 58 |
| `Planar.BEK.Refines.profile` | [BEKSequence.lean](BEKSequence.lean) | 65 |
| `Planar.BEK.profile` | [BEKSequence.lean](BEKSequence.lean) | 79 |
| `Planar.BEK.model_le_iff` | [BEKPositions.lean](BEKPositions.lean) | 17 |
| `Planar.BEK.model_eq_iff` | [BEKPositions.lean](BEKPositions.lean) | 23 |
| `Planar.BEK.compact` | [BEKPositions.lean](BEKPositions.lean) | 27 |
| `Planar.BEK.upward` | [BEKPositions.lean](BEKPositions.lean) | 42 |
| `Planar.BEK.extreme` | [BEKPositions.lean](BEKPositions.lean) | 50 |
| `Planar.BEK.Frame.positions` | [BEKPositions.lean](BEKPositions.lean) | 59 |
| `Planar.BEK.same_iff` | [BEKShape.lean](BEKShape.lean) | 21 |
| `Planar.BEK.position_iff` | [BEKShape.lean](BEKShape.lean) | 39 |
| `Planar.BEK.dichotomy` | [BEKShape.lean](BEKShape.lean) | 55 |
| `Planar.BEK.models` | [BEKResult.lean](BEKResult.lean) | 16 |
| `Planar.BEK.extremal_all_iff` | [BEKResult.lean](BEKResult.lean) | 32 |
| `Planar.BEK.attained` | [BEKResult.lean](BEKResult.lean) | 51 |

## 截面导数、固定归一化与形状必要性

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEG.necessary` | [BEGNecessary.lean](BEGNecessary.lean) | 36 |
| `Planar.BEG.cell_add` | [BEGBase.lean](BEGBase.lean) | 14 |
| `Planar.BEG.facets` | [BEGBase.lean](BEGBase.lean) | 17 |
| `Planar.BEG.bounds` | [BEGBase.lean](BEGBase.lean) | 30 |
| `Planar.BEG.mass_add` | [BEGBase.lean](BEGBase.lean) | 48 |
| `Planar.BEG.mass_left` | [BEGBase.lean](BEGBase.lean) | 55 |
| `Planar.BEG.mass_right` | [BEGBase.lean](BEGBase.lean) | 60 |
| `Planar.BEG.polynomial` | [BEGBase.lean](BEGBase.lean) | 65 |
| `Planar.BEG.atom` | [BEGBase.lean](BEGBase.lean) | 70 |
| `Planar.BEG.area_smul` | [BEGScale.lean](BEGScale.lean) | 39 |
| `Planar.BEG.positive_iff` | [BEGScale.lean](BEGScale.lean) | 47 |
| `Planar.BEG.of_areas` | [BEGSolve.lean](BEGSolve.lean) | 16 |
| `Planar.BEG.solve` | [BEGSolve.lean](BEGSolve.lean) | 29 |
| `Planar.BEG.balance` | [BEGSolve.lean](BEGSolve.lean) | 62 |
| `Planar.BEG.area_off` | [BEGResult.lean](BEGResult.lean) | 12 |
| `Planar.BEG.translate` | [BEGResult.lean](BEGResult.lean) | 20 |
| `Planar.BEG.solve_zero` | [BEGResult.lean](BEGResult.lean) | 41 |
| `Planar.BEG.marked` | [BEGResult.lean](BEGResult.lean) | 54 |
| `Planar.BEG.midpoint` | [BEGMark.lean](BEGMark.lean) | 15 |
| `Planar.BEG.anchor` | [BEGMark.lean](BEGMark.lean) | 31 |
| `Planar.BEG.fixed` | [BEGNecessary.lean](BEGNecessary.lean) | 13 |

## 保留给定坐标的紧性定理

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.LU.fixed_compactness` | [BEGFixed.lean](BEGFixed.lean) | 14 |

## 极值形状的全高度真实密度实现

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEL.realize` | [BELResult.lean](BELResult.lean) | 30 |
| `Planar.BEL.compare` | [BELGeometry.lean](BELGeometry.lean) | 15 |
| `Planar.BEL.near` | [BELGeometry.lean](BELGeometry.lean) | 41 |
| `Planar.BEL.segment` | [BELShift.lean](BELShift.lean) | 15 |
| `Planar.BEL.path` | [BELShift.lean](BELShift.lean) | 23 |
| `Planar.BEL.energy` | [BELShift.lean](BELShift.lean) | 29 |
| `Planar.BEL.value` | [BELShift.lean](BELShift.lean) | 35 |
| `Planar.BEL.centered` | [BELShift.lean](BELShift.lean) | 54 |
| `Planar.BEL.fit` | [BELSample.lean](BELSample.lean) | 22 |
| `Planar.BEL.actual` | [BELDensity.lean](BELDensity.lean) | 15 |
| `Planar.BEL.scaled_near` | [BELDensity.lean](BELDensity.lean) | 39 |
| `Planar.BEL.good` | [BELGood.lean](BELGood.lean) | 18 |
| `Planar.BEL.unit_eq` | [BELNormalize.lean](BELNormalize.lean) | 14 |
| `Planar.BEL.unit_scale` | [BELNormalize.lean](BELNormalize.lean) | 25 |
| `Planar.BEL.normalized` | [BELNormalize.lean](BELNormalize.lean) | 31 |
| `Planar.BEL.peak_near` | [BELPeak.lean](BELPeak.lean) | 17 |

## 保留基体和标记的局部价格估计

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEY.shape` | [BEYShape.lean](BEYShape.lean) | 34 |
| `Planar.BEY.forget` | [BEYBase.lean](BEYBase.lean) | 29 |
| `Planar.BEY.Sample.rate` | [BEYBase.lean](BEYBase.lean) | 47 |
| `Planar.BEY.Sample.poly` | [BEYLocal.lean](BEYLocal.lean) | 12 |
| `Planar.BEY.local_bound` | [BEYLocal.lean](BEYLocal.lean) | 23 |
| `Planar.BEY.local_price` | [BEYLocal.lean](BEYLocal.lean) | 38 |
| `Planar.BEY.shape_iff` | [BEYShape.lean](BEYShape.lean) | 12 |
| `Planar.BEY.extremal` | [BEYShape.lean](BEYShape.lean) | 48 |

## 双多面体逼近、有限模型上确界及固定法向化简

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEJ.supremum` | [BEJResult.lean](BEJResult.lean) | 49 |
| `Planar.BEJ.shape_iff` | [BEJShape.lean](BEJShape.lean) | 33 |
| `Planar.BEJ.approximate` | [BEJApprox.lean](BEJApprox.lean) | 12 |
| `Planar.BEJ.sequence` | [BEJApprox.lean](BEJApprox.lean) | 33 |
| `Planar.BEJ.fixed` | [BEJSample.lean](BEJSample.lean) | 15 |
| `Planar.BEJ.close` | [BEJSample.lean](BEJSample.lean) | 40 |
| `Planar.BEJ.replace_tests` | [BEJShape.lean](BEJShape.lean) | 17 |
| `Planar.BEJ.extremal` | [BEJShape.lean](BEJShape.lean) | 41 |
| `Planar.BEJ.subset` | [BEJResult.lean](BEJResult.lean) | 15 |
| `Planar.BEJ.dense` | [BEJResult.lean](BEJResult.lean) | 19 |
| `Planar.BEJ.closure_eq` | [BEJResult.lean](BEJResult.lean) | 26 |
| `Planar.BEJ.approach` | [BEJResult.lean](BEJResult.lean) | 30 |
| `Planar.BEJ.least` | [BEJResult.lean](BEJResult.lean) | 40 |
| `Planar.BEJ.shift` | [BEJShift.lean](BEJShift.lean) | 12 |
| `Planar.BEJ.envelope_max` | [BEJEnvelope.lean](BEJEnvelope.lean) | 17 |
| `Planar.BEJ.nested_energy` | [BEJEnvelope.lean](BEJEnvelope.lean) | 22 |
| `Planar.BEJ.envelope_data` | [BEJEnvelope.lean](BEJEnvelope.lean) | 45 |
| `Planar.BEJ.EnvelopeSample.sample` | [BEJEnvelope.lean](BEJEnvelope.lean) | 79 |
| `Planar.BEJ.envelope_gain` | [BEJEnvelope.lean](BEJEnvelope.lean) | 89 |
| `Planar.BEJ.envelope_sample` | [BEJEnvelope.lean](BEJEnvelope.lean) | 115 |
| `Planar.BEJ.envelope_approach` | [BEJEnvelope.lean](BEJEnvelope.lean) | 125 |
| `Planar.BEJ.envelope_least` | [BEJEnvelope.lean](BEJEnvelope.lean) | 133 |
| `Planar.BEJ.envelope_supremum` | [BEJEnvelope.lean](BEJEnvelope.lean) | 144 |
| `Planar.BEJ.envelope_shape_iff` | [BEJEnvelope.lean](BEJEnvelope.lean) | 156 |

## 自测、截断配对及两次极限的合并

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BER.tests` | [BERTests.lean](BERTests.lean) | 54 |
| `Planar.BER.join` | [BERTests.lean](BERTests.lean) | 17 |
| `Planar.BER.limit` | [BERLimit.lean](BERLimit.lean) | 13 |
| `Planar.BER.self_test` | [BERSelf.lean](BERSelf.lean) | 11 |
| `Planar.BER.tail_test` | [BERTail.lean](BERTail.lean) | 13 |
| `Planar.BER.self_cost` | [BERScalar.lean](BERScalar.lean) | 20 |
| `Planar.BER.tail_cost` | [BERScalar.lean](BERScalar.lean) | 31 |
| `Planar.BER.radial` | [BERScalar.lean](BERScalar.lean) | 41 |

## 混合面积导数和能量配对

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEM.cauchy` | [BEMCauchy.lean](BEMCauchy.lean) | 24 |
| `Planar.BEM.formula` | [BEMBase.lean](BEMBase.lean) | 15 |
| `Planar.BEM.eval` | [BEMBase.lean](BEMBase.lean) | 21 |
| `Planar.BEM.zero` | [BEMBase.lean](BEMBase.lean) | 25 |
| `Planar.BEM.coeff` | [BEMBase.lean](BEMBase.lean) | 28 |
| `Planar.BEM.first` | [BEMBase.lean](BEMBase.lean) | 36 |
| `Planar.BEM.lin_diff` | [BEMLinear.lean](BEMLinear.lean) | 10 |
| `Planar.BEM.diag` | [BEMLinear.lean](BEMLinear.lean) | 15 |
| `Planar.BEM.add` | [BEMLinear.lean](BEMLinear.lean) | 20 |
| `Planar.BEM.scale` | [BEMLinear.lean](BEMLinear.lean) | 30 |
| `Planar.BEM.finger` | [BEMJet.lean](BEMJet.lean) | 12 |
| `Planar.BEM.jets` | [BEMJet.lean](BEMJet.lean) | 23 |
| `Planar.BEM.moving` | [BEMJet.lean](BEMJet.lean) | 32 |
| `Planar.BEM.identify` | [BEMMixed.lean](BEMMixed.lean) | 9 |
| `Planar.BEM.derivative` | [BEMMixed.lean](BEMMixed.lean) | 33 |
| `Planar.BEM.symm` | [BEMMixed.lean](BEMMixed.lean) | 43 |
| `Planar.BEM.mixed_add` | [BEMBilinear.lean](BEMBilinear.lean) | 11 |
| `Planar.BEM.mixed_scale` | [BEMBilinear.lean](BEMBilinear.lean) | 19 |
| `Planar.BEM.twice` | [BEMBilinear.lean](BEMBilinear.lean) | 26 |
| `Planar.BEM.mixed_self` | [BEMBilinear.lean](BEMBilinear.lean) | 31 |
| `Planar.BEM.polar` | [BEMBilinear.lean](BEMBilinear.lean) | 35 |
| `Planar.BEM.flip` | [BEMEnergy.lean](BEMEnergy.lean) | 14 |
| `Planar.BEM.cross_add` | [BEMEnergy.lean](BEMEnergy.lean) | 17 |
| `Planar.BEM.cross_scale` | [BEMEnergy.lean](BEMEnergy.lean) | 23 |
| `Planar.BEM.energy` | [BEMEnergy.lean](BEMEnergy.lean) | 28 |
| `Planar.BEM.diagonal` | [BEMEnergy.lean](BEMEnergy.lean) | 33 |
| `Planar.BEM.basis` | [BEMEnergy.lean](BEMEnergy.lean) | 42 |
| `Planar.BEM.pencil` | [BEMCauchy.lean](BEMCauchy.lean) | 11 |
| `Planar.BEM.facets` | [BEMFacet.lean](BEMFacet.lean) | 12 |
| `Planar.BEM.complete` | [BEMFan.lean](BEMFan.lean) | 14 |
| `Planar.BEM.layers` | [BEMFan.lean](BEMFan.lean) | 26 |
| `Planar.BEM.reverse` | [BEMEnd.lean](BEMEnd.lean) | 13 |
| `Planar.BEM.recover` | [BEMEnd.lean](BEMEnd.lean) | 22 |
| `Planar.BEM.step` | [BEMEnd.lean](BEMEnd.lean) | 28 |
| `Planar.BEM.endpoint` | [BEMEnd.lean](BEMEnd.lean) | 31 |
| `Planar.BEM.normalize` | [BEMUnit.lean](BEMUnit.lean) | 12 |
| `Planar.BEM.integrate` | [BEMAtoms.lean](BEMAtoms.lean) | 22 |
| `Planar.BEM.atoms` | [BEMAtoms.lean](BEMAtoms.lean) | 31 |

## 法向读数插值、面积权重迁移和显式误差

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEN.pairing` | [BENPair.lean](BENPair.lean) | 18 |
| `Planar.BEN.SupportDiff.neg` | [BENBase.lean](BENBase.lean) | 15 |
| `Planar.BEN.SupportDiff.add` | [BENBase.lean](BENBase.lean) | 19 |
| `Planar.BEN.SupportDiff.max` | [BENBase.lean](BENBase.lean) | 26 |
| `Planar.BEN.SupportDiff.min` | [BENBase.lean](BENBase.lean) | 36 |
| `Planar.BEN.zero` | [BENBase.lean](BENBase.lean) | 44 |
| `Planar.BEN.const` | [BENBase.lean](BENBase.lean) | 47 |
| `Planar.BEN.point` | [BENBase.lean](BENBase.lean) | 54 |
| `Planar.BEN.separate` | [BENHat.lean](BENHat.lean) | 11 |
| `Planar.BEN.hat` | [BENHat.lean](BENHat.lean) | 22 |
| `Planar.BEN.arrow` | [BENHat.lean](BENHat.lean) | 37 |
| `Planar.BEN.interpolate` | [BENHat.lean](BENHat.lean) | 45 |
| `Planar.BEN.surface` | [BENSurface.lean](BENSurface.lean) | 13 |
| `Planar.BEN.unit` | [BENRows.lean](BENRows.lean) | 17 |
| `Planar.BEN.extend` | [BENRows.lean](BENRows.lean) | 23 |
| `Planar.BEN.weights` | [BENRows.lean](BENRows.lean) | 41 |
| `Planar.BEN.transport` | [BENRows.lean](BENRows.lean) | 46 |
| `Planar.BEN.total` | [BENMass.lean](BENMass.lean) | 16 |
| `Planar.BEN.mixed_total` | [BENMass.lean](BENMass.lean) | 22 |
| `Planar.BEN.bound` | [BENMass.lean](BENMass.lean) | 30 |
| `Planar.BEN.row` | [BENTail.lean](BENTail.lean) | 17 |
| `Planar.BEN.linear_integral` | [BENTail.lean](BENTail.lean) | 32 |
| `Planar.BEN.clip` | [BENClip.lean](BENClip.lean) | 16 |
| `Planar.BEN.expand` | [BENExpand.lean](BENExpand.lean) | 15 |
| `Planar.BEN.polytope` | [BENPair.lean](BENPair.lean) | 15 |

## 平衡系数和扰动体构造

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEA.cap_pos` | [BEABase.lean](BEABase.lean) | 16 |
| `Planar.BEA.test` | [BEACertificate.lean](BEACertificate.lean) | 20 |
| `Planar.BEA.build` | [BEACertificate.lean](BEACertificate.lean) | 38 |
| `Planar.BEA.Built.center` | [BEATranslate.lean](BEATranslate.lean) | 11 |
| `Planar.BEA.Built.translate` | [BEATranslate.lean](BEATranslate.lean) | 17 |
| `Planar.BEA.Built.bounds` | [BEATranslate.lean](BEATranslate.lean) | 21 |
| `Planar.BEA.Built.reverse` | [BEATranslate.lean](BEATranslate.lean) | 32 |
| `Planar.BEA.Built.price` | [BEATranslate.lean](BEATranslate.lean) | 44 |
| `Planar.BEA.Built.test` | [BEATranslate.lean](BEATranslate.lean) | 52 |
| `Planar.BEA.Built.charge` | [BEATranslate.lean](BEATranslate.lean) | 60 |
| `Planar.BEA.marked` | [BEAResult.lean](BEAResult.lean) | 14 |
| `Planar.BEA.uniform` | [BEAResult.lean](BEAResult.lean) | 20 |
| `Planar.BEA.varying` | [BEAResult.lean](BEAResult.lean) | 26 |
| `Planar.BEA.limits` | [BEAResult.lean](BEAResult.lean) | 34 |
| `Planar.BEA.sequence` | [BEAResult.lean](BEAResult.lean) | 49 |

## 截面体积与几何变化

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEF.mass_nn` | [BEFBase.lean](BEFBase.lean) | 20 |
| `Planar.BEF.section_info` | [BEFBase.lean](BEFBase.lean) | 23 |
| `Planar.BEF.support` | [BEFBase.lean](BEFBase.lean) | 29 |
| `Planar.BEF.face_add` | [BEFBase.lean](BEFBase.lean) | 35 |
| `Planar.BEF.section_add` | [BEFBase.lean](BEFBase.lean) | 58 |
| `Planar.BEF.mass_cell` | [BEFBase.lean](BEFBase.lean) | 72 |
| `Planar.BEF.bm` | [BEFBM.lean](BEFBM.lean) | 10 |
| `Planar.BEF.mono` | [BEFBound.lean](BEFBound.lean) | 10 |
| `Planar.BEF.lower` | [BEFBound.lean](BEFBound.lean) | 22 |
| `Planar.BEF.pad_solid` | [BEFPad.lean](BEFPad.lean) | 13 |
| `Planar.BEF.pad_dist` | [BEFPad.lean](BEFPad.lean) | 20 |
| `Planar.BEF.sum_solid` | [BEFPad.lean](BEFPad.lean) | 39 |
| `Planar.BEF.pad_volume` | [BEFPad.lean](BEFPad.lean) | 46 |
| `Planar.BEF.summand_poly` | [BEFPoly.lean](BEFPoly.lean) | 11 |
| `Planar.BEF.polynomial` | [BEFPoly.lean](BEFPoly.lean) | 27 |
| `Planar.BEF.atom` | [BEFResult.lean](BEFResult.lean) | 13 |
| `Planar.BEF.mass_smul` | [BEGScale.lean](BEGScale.lean) | 14 |

## 体积、混合量与平衡恒等式

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEH.root_pow` | [BEHFirst.lean](BEHFirst.lean) | 11 |
| `Planar.BEH.first` | [BEHFirst.lean](BEHFirst.lean) | 16 |
| `Planar.BEH.scalar` | [BEHScalar.lean](BEHScalar.lean) | 18 |
| `Planar.BEH.read` | [BEHGeometry.lean](BEHGeometry.lean) | 13 |
| `Planar.BEH.sum` | [BEHGeometry.lean](BEHGeometry.lean) | 18 |
| `Planar.BEH.reverse` | [BEHGeometry.lean](BEHGeometry.lean) | 24 |
| `Planar.BEH.lower` | [BEHGeometry.lean](BEHGeometry.lean) | 33 |
| `Planar.BEH.estimate` | [BEHGeometry.lean](BEHGeometry.lean) | 49 |
| `Planar.BEH.limits` | [BEHResult.lean](BEHResult.lean) | 9 |
| `Planar.BEH.charge` | [BEHResult.lean](BEHResult.lean) | 27 |
| `Planar.BEH.perturb` | [BEHResult.lean](BEHResult.lean) | 36 |
| `Planar.BEH.power_lower` | [BEHExact.lean](BEHExact.lean) | 11 |
| `Planar.BEH.ratio` | [BEHExact.lean](BEHExact.lean) | 30 |

## 扰动体平移、紧性和一致支撑估计

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEI.sum_bound` | [BEIBound.lean](BEIBound.lean) | 12 |
| `Planar.BEI.radius_bound` | [BEIBound.lean](BEIBound.lean) | 26 |
| `Planar.BEI.equality` | [BEIFixed.lean](BEIFixed.lean) | 10 |
| `Planar.BEI.first_limit` | [BEIFixed.lean](BEIFixed.lean) | 32 |
| `Planar.BEI.bounded` | [BEICompact.lean](BEICompact.lean) | 10 |
| `Planar.BEI.control` | [BEICompact.lean](BEICompact.lean) | 21 |
| `Planar.BEI.close` | [BEICompact.lean](BEICompact.lean) | 36 |
| `Planar.BEI.align` | [BEIAlign.lean](BEIAlign.lean) | 14 |
| `Planar.BEI.dual_bound` | [BEIRead.lean](BEIRead.lean) | 10 |
| `Planar.BEI.uniform` | [BEIRead.lean](BEIRead.lean) | 34 |
| `Planar.BEI.perturb` | [BEIResult.lean](BEIResult.lean) | 15 |
| `Planar.BEI.drift` | [BEISmall.lean](BEISmall.lean) | 14 |
| `Planar.BEI.small` | [BEISmall.lean](BEISmall.lean) | 45 |

## 带标记积分极小化及一致收敛

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEO.prices` | [BEOBase.lean](BEOBase.lean) | 31 |
| `Planar.BEO.pospart` | [BEOBase.lean](BEOBase.lean) | 38 |
| `Planar.BEO.fee_lower` | [BEOBase.lean](BEOBase.lean) | 48 |
| `Planar.BEO.fee_lip` | [BEOBase.lean](BEOBase.lean) | 64 |
| `Planar.BEO.fee_bound` | [BEOBase.lean](BEOBase.lean) | 84 |
| `Planar.BEO.residual_int` | [BEOInt.lean](BEOInt.lean) | 12 |
| `Planar.BEO.fee_int` | [BEOInt.lean](BEOInt.lean) | 19 |
| `Planar.BEO.fit_nonneg` | [BEOInt.lean](BEOInt.lean) | 31 |
| `Planar.BEO.value_le` | [BEOInt.lean](BEOInt.lean) | 37 |
| `Planar.BEO.fit_lower` | [BEOInt.lean](BEOInt.lean) | 48 |
| `Planar.BEO.fit_lip` | [BEOInt.lean](BEOInt.lean) | 60 |
| `Planar.BEO.stationary` | [BEOCoercive.lean](BEOCoercive.lean) | 12 |
| `Planar.BEO.zero_ball` | [BEOCoercive.lean](BEOCoercive.lean) | 17 |
| `Planar.BEO.fee_hom` | [BEOCoercive.lean](BEOCoercive.lean) | 34 |
| `Planar.BEO.zero_hom` | [BEOCoercive.lean](BEOCoercive.lean) | 43 |
| `Planar.BEO.fit_continuous` | [BEOCoercive.lean](BEOCoercive.lean) | 54 |
| `Planar.BEO.fit_zero` | [BEOAttain.lean](BEOAttain.lean) | 12 |
| `Planar.BEO.control` | [BEOAttain.lean](BEOAttain.lean) | 16 |
| `Planar.BEO.attained` | [BEOAttain.lean](BEOAttain.lean) | 30 |
| `Planar.BEO.angular` | [BEOLimit.lean](BEOLimit.lean) | 14 |
| `Planar.BEO.residual_bound` | [BEOLimit.lean](BEOLimit.lean) | 26 |
| `Planar.BEO.residual_limit` | [BEOLimit.lean](BEOLimit.lean) | 40 |
| `Planar.BEO.fixed` | [BEOStable.lean](BEOStable.lean) | 28 |
| `Planar.BEO.Flow.stable` | [BEOStable.lean](BEOStable.lean) | 31 |
| `Planar.BEO.refl` | [BEOUniform.lean](BEOUniform.lean) | 19 |
| `Planar.BEO.Close.mass` | [BEOUniform.lean](BEOUniform.lean) | 22 |
| `Planar.BEO.Flow.compare` | [BEOUniform.lean](BEOUniform.lean) | 37 |
| `Planar.BEO.Flow.uniform` | [BEOUniform.lean](BEOUniform.lean) | 53 |
| `Planar.BEO.Flow.barrier` | [BEOCompact.lean](BEOCompact.lean) | 15 |
| `Planar.BEO.Flow.compact` | [BEOCompact.lean](BEOCompact.lean) | 38 |
| `Planar.BEO.Flow.minimizers` | [BEOCompact.lean](BEOCompact.lean) | 50 |
| `Planar.BEO.payoff` | [BEOPayoff.lean](BEOPayoff.lean) | 13 |
| `Planar.BEO.contact_payoff` | [BEOPayoff.lean](BEOPayoff.lean) | 37 |
| `Planar.BEO.constant` | [BEOResult.lean](BEOResult.lean) | 13 |
| `Planar.BEO.Flow.values` | [BEOResult.lean](BEOResult.lean) | 20 |
| `Planar.BEO.Flow.limit` | [BEOResult.lean](BEOResult.lean) | 33 |

## 固定价格和两组标记的极限

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEP.support_bound` | [BEPField.lean](BEPField.lean) | 14 |
| `Planar.BEP.support_lip` | [BEPField.lean](BEPField.lean) | 22 |
| `Planar.BEP.field_square` | [BEPField.lean](BEPField.lean) | 34 |
| `Planar.BEP.field_int` | [BEPField.lean](BEPField.lean) | 38 |
| `Planar.BEP.tests` | [BEPField.lean](BEPField.lean) | 43 |
| `Planar.BEP.artificial` | [BEPFlow.lean](BEPFlow.lean) | 13 |
| `Planar.BEP.genuine` | [BEPFlow.lean](BEPFlow.lean) | 20 |
| `Planar.BEP.strong` | [BEPFlow.lean](BEPFlow.lean) | 28 |
| `Planar.BEP.close` | [BEPRecovery.lean](BEPRecovery.lean) | 17 |
| `Planar.BEP.recovery_uniform` | [BEPRecovery.lean](BEPRecovery.lean) | 28 |
| `Planar.BEP.recovery` | [BEPRecovery.lean](BEPRecovery.lean) | 38 |
| `Planar.BEP.translate` | [BEPTransfer.lean](BEPTransfer.lean) | 14 |
| `Planar.BEP.translate_value` | [BEPTransfer.lean](BEPTransfer.lean) | 23 |
| `Planar.BEP.transfer` | [BEPTransfer.lean](BEPTransfer.lean) | 39 |
| `Planar.BEP.diameter` | [BEPTransfer.lean](BEPTransfer.lean) | 47 |
| `Planar.BEP.uniform` | [BEPUniform.lean](BEPUniform.lean) | 15 |
| `Planar.BEP.transfer_eventually` | [BEPUniform.lean](BEPUniform.lean) | 36 |
| `Planar.BEP.value_le_peak` | [BEPScore.lean](BEPScore.lean) | 14 |
| `Planar.BEP.peak_le` | [BEPScore.lean](BEPScore.lean) | 23 |
| `Planar.BEP.scalar` | [BEPScalar.lean](BEPScalar.lean) | 15 |
| `Planar.BEP.path` | [BEPScalar.lean](BEPScalar.lean) | 39 |
| `Planar.BEP.maximum` | [BEPScalar.lean](BEPScalar.lean) | 48 |
| `Planar.BEP.fee_add` | [BEPSpatial.lean](BEPSpatial.lean) | 17 |
| `Planar.BEP.spatial` | [BEPSpatial.lean](BEPSpatial.lean) | 32 |
| `Planar.BEP.compact` | [BEPSpatial.lean](BEPSpatial.lean) | 53 |
| `Planar.BEP.saddle` | [BEPSaddle.lean](BEPSaddle.lean) | 17 |
| `Planar.BEP.fixed_price` | [BEPSaddle.lean](BEPSaddle.lean) | 42 |
| `Planar.BEP.pair` | [BEPResult.lean](BEPResult.lean) | 20 |
| `Planar.BEP.aligned` | [BEPResult.lean](BEPResult.lean) | 33 |

## 慢尺度选择和统一误差

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEQ.eventual` | [BEQBase.lean](BEQBase.lean) | 19 |
| `Planar.BEQ.compact` | [BEQBase.lean](BEQBase.lean) | 29 |
| `Planar.BEQ.uniform` | [BEQBase.lean](BEQBase.lean) | 45 |
| `Planar.BEQ.slow` | [BEQScale.lean](BEQScale.lean) | 21 |
| `Planar.BEQ.eventual_window` | [BEQScale.lean](BEQScale.lean) | 49 |
| `Planar.BEQ.scaled` | [BEQScale.lean](BEQScale.lean) | 64 |
| `Planar.BEQ.Control.errors` | [BEQScale.lean](BEQScale.lean) | 73 |
| `Planar.BEQ.Control.limit` | [BEQResult.lean](BEQResult.lean) | 12 |
| `Planar.BEQ.Control.upper` | [BEQResult.lean](BEQResult.lean) | 26 |
| `Planar.BEQ.transfer` | [BEQResult.lean](BEQResult.lean) | 43 |
| `Planar.BEQ.choose_scale` | [BEQBridge.lean](BEQBridge.lean) | 15 |
| `Planar.BEQ.Control.bridge` | [BEQBridge.lean](BEQBridge.lean) | 32 |

## 截断尾项与集中控制

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BET.excess_le` | [BETBase.lean](BETBase.lean) | 22 |
| `Planar.BET.excess_diff` | [BETBase.lean](BETBase.lean) | 26 |
| `Planar.BET.trace_mem` | [BETBase.lean](BETBase.lean) | 31 |
| `Planar.BET.trace_l1` | [BETBase.lean](BETBase.lean) | 35 |
| `Planar.BET.avg_int` | [BETBase.lean](BETBase.lean) | 58 |
| `Planar.BET.signed_parts` | [BETClip.lean](BETClip.lean) | 12 |
| `Planar.BET.tail_eq` | [BETClip.lean](BETClip.lean) | 19 |
| `Planar.BET.clip` | [BETClip.lean](BETClip.lean) | 42 |
| `Planar.BET.excess_sq` | [BETDecay.lean](BETDecay.lean) | 12 |
| `Planar.BET.fast` | [BETDecay.lean](BETDecay.lean) | 20 |
| `Planar.BET.tail_zero` | [BETDecay.lean](BETDecay.lean) | 52 |
| `Planar.BET.compose` | [BETMoving.lean](BETMoving.lean) | 12 |
| `Planar.BET.moving` | [BETMoving.lean](BETMoving.lean) | 20 |
| `Planar.BET.tail_limit` | [BETMoving.lean](BETMoving.lean) | 55 |
| `Planar.BET.mean_limit` | [BETMoving.lean](BETMoving.lean) | 62 |
| `Planar.BET.mean_bound` | [BETResult.lean](BETResult.lean) | 17 |
| `Planar.BET.upper_limit` | [BETResult.lean](BETResult.lean) | 23 |
| `Planar.BET.upper_zero` | [BETResult.lean](BETResult.lean) | 33 |

## 传递截断能量上界

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEU.tests` | [BEUResult.lean](BEUResult.lean) | 14 |
| `Planar.BEU.last` | [BEULast.lean](BEULast.lean) | 14 |

## 有限面与径向积分

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEV.normal` | [BEVBase.lean](BEVBase.lean) | 23 |
| `Planar.BEV.isolate` | [BEVBase.lean](BEVBase.lean) | 56 |
| `Planar.BEV.integral` | [BEVResult.lean](BEVResult.lean) | 12 |

## 法向积分的逐面计算

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEW.fit` | [BEWResult.lean](BEWResult.lean) | 23 |
| `Planar.BEW.artificial` | [BEWResult.lean](BEWResult.lean) | 38 |
| `Planar.BEW.artificial_value` | [BEWResult.lean](BEWResult.lean) | 48 |
| `Planar.BEW.real` | [BEWResult.lean](BEWResult.lean) | 56 |
| `Planar.BEW.real_value` | [BEWResult.lean](BEWResult.lean) | 67 |
| `Planar.BEW.center` | [BEWBill.lean](BEWBill.lean) | 12 |
| `Planar.BEW.real_bill` | [BEWBill.lean](BEWBill.lean) | 25 |

## 真实接触标记与有限面价格

| 定理 | 源码 | 行 |
|---|---|---:|
| `Planar.BEX.facets` | [BEXBase.lean](BEXBase.lean) | 15 |
| `Planar.BEX.center` | [BEXBase.lean](BEXBase.lean) | 46 |
| `Planar.BEX.centered` | [BEXBase.lean](BEXBase.lean) | 51 |
| `Planar.BEX.field_bill` | [BEXReal.lean](BEXReal.lean) | 13 |
| `Planar.BEX.bound` | [BEXReal.lean](BEXReal.lean) | 23 |
| `Planar.BEX.test` | [BEXReal.lean](BEXReal.lean) | 36 |
| `Planar.BEX.scaled` | [BEXReal.lean](BEXReal.lean) | 46 |
| `Planar.BEX.dual` | [BEXResult.lean](BEXResult.lean) | 14 |
| `Planar.BEX.mark` | [BEXResult.lean](BEXResult.lean) | 24 |
| `Planar.BEX.perturb` | [BEXResult.lean](BEXResult.lean) | 41 |
