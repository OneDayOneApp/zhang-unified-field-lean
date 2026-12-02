# 逐条核验清单

本文件是 [README.md](README.md) 中勾选清单的**可核验索引**：每一条都列出对应的 Lean 声明，
名称全部由 [ChecklistAudit.lean](ChecklistAudit.lean) 自动 `#check` 与 `#print axioms`。

- 状态：`[x]` 已证 / `[ ]` 未决
- 「范围」列写出该条成立所需的前提或限制
- 复核方式见文末

---

## P1 · 动量导数与力（5/5）

| # | 条目 | 状态 | 关键声明 | 文件 | 范围 |
| --- | --- | --- | --- | --- | --- |
| P1-1 | §5.2 四个带符号候选项 | [x] | `MomentumTerms`、`momentumTerms`、`magneticLorentzForce` | `FieldChecks` | 同一参考系；SI 下两项单位均为 N |
| P1-2 | 电场力对应条件 | [x] | `electric_match_iff` | `FieldChecks` | 电荷非零 |
| P1-3 | 磁场力必要条件 | [x] | `magnetic_match_forces_mass_rate_zero`、`mass_terms_zero`、`magnetic_candidate_at_rest` | `FieldChecks` | 速度平方非零 |
| P1-4 | 惯性项与引力的符号 | [x] | `testBodyGravityForce`、`inertial_balances_gravity_iff`、`inertial_equals_gravity_iff` | `InertialForceChecks` | 质量非零；同一参考系与测试质量 |
| P1-5 | 核力耦合律及其后果 | [x] | `nuclearForce`、`nuclearForce_eq_momentumCandidate`、`nuclearForce_at_rest`、`nuclearForce_constant_radius`、`nuclearForce_tangential`、`no_radial_from_scalar_coupling` | `NuclearCoupling` | 标量耦合；结论为负面（切向、∝速度） |

## P2 · 场与源（12/13）

| # | 条目 | 状态 | 关键声明 | 文件 | 范围 |
| --- | --- | --- | --- | --- | --- |
| P2-1 | 位移线密度 | [x] | `common_density_iff`、`uniform_density_eq_average`、`total_count_does_not_imply_uniform`、`uniform_angular_density_average` | `FieldChecks`、`SolidAngleMeasure` | 角测度非零 |
| P2-2 | 引力通量 | [x] | `gravity_radial`、`gravity_spherical_flux`、`gravity_flux_from_count`、`gravity_sphere_integral` | `UnifiedField`、`SolidAngleMeasure` | 半径与全立体角非零 |
| P2-3 | 匀速运动电荷的麦克斯韦方程 | [x] | `movingElectricAt_spatial`、`movingElectricAt_time`、`movingMagneticAt_derivatives`、`moving_fields_maxwell_at_derivatives` | `MovingFieldCalculus`、`FieldChecks` | 分母 `ellipsoidSq > 0`；c = 1 |
| P2-4 | 核力猜想的两条推论 | [x] | `NuclearFieldHypothesis`、`nuclear_hypothesis_at_rest`、`nuclear_hypothesis_constant_radius` | `NuclearFieldChecks` | 第 9 章对应假设 |
| P2-5 | 螺旋够不到轴线/球冠 | [x] | `helix_misses_axis`、`helix_no_axial_sphere_point`、`helix_misses_off_cylinder` | `HelixSourceChecks` | 半径非零；单位圆条件 |
| P2-6 | 流线族的方向、权重、计数测度 | [x] | `LineFamily`、`mass_of_uniform_family`、`induced_flux_from_count`、`familyMass_independent_of_directions`、`no_common_density_of_unequal_weights`、`inducedField_flux` | `StreamlineFamily` | 总角测度非零 |
| P2-7 | 狄拉克源与弱连续性 | [x] | `chargeWorldline`、`chargeSourceAction`、`moving_charge_weak_continuity_boundary`、`moving_charge_weak_continuity` | `PointChargeSource` | 测试函数在时间端点消失 |
| P2-8 | 椭球电通量与磁通 | [x] | `chargeEllipsoidPoint`、`chargeEllipsoidAreaVector`、`moving_electric_ellipsoid_normal`、`moving_magnetic_ellipsoid_normal`、`moving_charge_ellipsoid_flux` | `MovingChargeFlux` | 参考球测度模型；半径、介电常数、全立体角非零 |
| P2-9 | 分布可用的线性化简 | [x] | `moduleDivergence`、`moduleCurl`、`axisMagneticColumn`、`ampere_from_gauss_for_translation`、`magnetic_gauss_from_longitudinal_faraday` | `MaxwellSourceReduction` | 模层面，适用于分布 |
| P2-10 | 逆平方界、局部可积、配对 | [x] | `movingElectricCoordinate_bound`、`movingElectricCoordinate_locallyIntegrable`、`movingMagneticCoordinates_locallyIntegrable`、`movingElectricCoordinate_integrable_against_test` | `MovingChargeIntegrability` | `s > 0`，`s² = 1 − β²`（亚光速） |
| P2-11 | 定半径切向场对比 Yukawa | [x] | `yukawaRadialForce`、`yukawaRadialForce_nonzero`、`nuclear_tangential_differs_from_yukawa` | `NuclearComparison` | 耦合、半径、质量为正；标量转换系数 |
| P2-12 | 独立核力源与边界条件 | [x] | `screening`、`screenedCoupling`、`nuclearField`、`nuclearField_radial`、`nuclearField_radial_eq_yukawa`、`nuclearField_attractive`、`screenedCoupling_decay`、`ansatz_depends_on_velocity`、`nuclearField_flux` | `NuclearSource` | 屏蔽因子为独立边界条件 |
| P2-13 | 分布形式的电高斯定律与法拉第定律 | [x] | 见 [P2-13.md](P2-13.md) 的 21 项分解 | `EllipsoidArea`、`EllipsoidFlux`、`SurfaceMeasure`、`FieldTrace`、`FieldBox`、`FieldWeak`、`FieldCompact2`、`GaussCoefficient`、`MaxwellSource` | 21/21 完成 |

### P2-13 的四步分解

| 子项 | 状态 | 关键声明 |
| --- | --- | --- |
| (a) 几何核心：面积元 = 余因子向量 | [x] | `sphereParam`、`cofactorVector`、`sphere_cross`、`ellipsoid_cross`、`area_scaling` |
| (a) 面积分桥接 | [x] | `areaFactor`、`ellipsoidUnitNormal`、`flux_integrand_eq`、`flux_as_surface_integral`、`moving_charge_surface_flux` |
| (a) 曲面测度与换元 | [x] | `ellipsoidSurfaceMeasure`、`integral_ellipsoidSurfaceMeasure` |
| (b) 分部积分的地基 | [x] | `MeasureTheory.flux_zero_of_divergence_free` |
| (b) 电场分量的连续性与 C¹ | [x] | `Qsq`、`contDiffOn_Qsq`、`fieldComponent`、`continuousOn_fieldComponent`、`contDiffOn_fieldComponent`、`fieldComponent_vec3Coords` |
| (b) 组装成向量值 + `HasFDerivAt` | [x] | `fieldCoords`、`contDiffOn_fieldCoords`、`continuousOn_fieldCoords`、`hasFDerivAt_fieldCoords` |
| (b) 散度为零 | [x] | `deriv_fderiv_x/y/z`、`deriv_explicit_x/y/z`、`fderiv_trace_fieldCoords`（`fderiv` 的迹在 `{0 < Qsq}` 上为零） |
| (b) 坐标搬运 | [x] | `toFin`、`ofFin`、`ofFin_toFin`、`toFin_ofFin`、`fieldFin`、`fieldFin_apply` |
| (b) `fderiv` 搬运 | [x] | `toFinL`、`ofFinL`、`hasFDerivAt_fieldFin`、`fderiv_trace_fieldFin` |
| (b) 盒子实例化 | [x] | `continuousOn_fieldFin`、`flux_zero_of_box_away_from_charge` |
| (b) 切壳：阶梯分解 | [x] | `shell_subset`、`inner_subset_outer`（盒壳 = 六个砖块之并） |
| (b) 切壳路线 | [x] | 六砖块覆盖已证（`shell_subset`）；该路线已**弃用**——盒子链无法接上椭球 `q/ε`，改走极坐标路线（见下） |
| (d) 散度分解 | [x] | `fderiv_smul_field`、`div_smul_field`（`div(φ·E) = φ·div E + ∇φ·E`） |
| (d) 弱形式：电荷之外 `∫ ∇φ·E = 0` | [x] | `weak_divergence_free_off_charge` |
| (c) 一维光滑帽 | [x] | `Cutoff.hat`、`hat_nonneg`、`sum_hat_range` |
| (c) 三维乘积单位分解 | [x] | `gridPsi3`、`gridPsi3_contDiff`、`sum_gridPsi3_eq_one` |
| (c) 盒子光滑 bump | [x] | `boxBump`、`boxBump_contDiff`、`boxBump_eq_one/eq_zero/pos` |
| (c) 紧集到奇点的正距离 | [x] | `exists_cthickening_Qsq_pos` |
| (c) 网格参数（步长、层数、单元直径） | [x] | `exists_grid_parameters` |
| (c) 有限覆盖（网格单位分解） | [x] | 用 `GridPartition.sum_gridPsi3_eq_one` + `FieldCover.exists_grid_parameters`，弃用 bump 归一化路线 |
| (c) 被积函数的连续与可积 | [x] | `continuous_deriv_mul_field`、`integrable_deriv_mul_field` |
| (c) 单元坐标刻画（Icc ↔ 缩放坐标、非零 ⇒ 开单元） | [x] | `mem_Icc_cell_iff`、`gridPsi3_ne_zero_coords` |
| (c) 逐块求和 | [x] | `weak_divergence_free_off_charge_compact`（任意紧支撑的弱形式） |
| (c) 定系数：极坐标与球面面积基础件 | [x] | `CoulombPrep`（`polar_decomposition`、`toSphere=4π`、`radial_ftc`） |
| (c) 定系数：线性换元与 `Q = ‖Tx‖²` | [x] | `GaussDelta`（`Tmap`、`Tmap_det`、`Qsq_eq_sum_sq`、`fieldFin_eq_sqrt_sum`） |
| (c) 定系数主定理 | [x] | `GaussCoefficient.grad_dot_field_integral` |
| (c) δ 源实例化 | [x] | `MaxwellSource.ampere_maxwell_delta_source` |
| (c) 边界极限 → δ 源 | [x] | `GaussCoefficient.grad_dot_field_integral`（定系数主定理） |
| (d) 实例化 `MaxwellSourceReduction`（无源） | [x] | `moduleDivergence_fieldDerivCols`、`ampere_maxwell_off_charge`（电荷之外 `curl B = ∂ₜE`） |
| (d) 实例化 `MaxwellSourceReduction`（δ 源） | [x] | `MaxwellSource.ampere_maxwell_delta_source` |

## P3 · 共同假设及其局限（8/8）

| # | 条目 | 状态 | 关键声明 | 文件 | 范围 |
| --- | --- | --- | --- | --- | --- |
| P3-1 | 共同运动模型与电荷独立 | [x] | `momentum_does_not_fix_electric_source` | `FieldChecks` | 相同动量数据可配两种电荷 |
| P3-2 | 不可唯一预测 | [x] | `no_electric_predictor_from_momentum_data` | `CommonSourceChecks` | 力度取决于「共同数据」签名 |
| P3-3 | 记录场的额外输入 | [x] | `geometricMass`、`coulombField`、`NuclearFieldHypothesis` | `UnifiedField`、`NuclearFieldChecks` | 定义层面，无单独定理 |
| P3-4 | 共同源的代数形式 | [x] | `CountedSource`、`CountedSource.strength`、`CountedSource.geometricMass_eq_strength` | `CommonSourceLaw` | 角测度非零 |
| P3-5 | 共同的几何核 | [x] | `inverse_square_flux`、`gravity_flux_common_kernel`、`coulomb_flux_common_kernel` | `CommonSourceLaw` | 常数 κ；参考球测度 |
| P3-6 | 标量计数的代价 | [x] | `CountedSource.strength_div_eq_coupling_div`、`CountedSource.charge_mass_ratio_universal`、`CountedSource.ratio_variation_needs_sector_data`、`SignedSource.scalar_cannot_separate` | `CommonSourceLaw`、`SectorSource` | 耦合非零；计数值非零 |
| P3-7 | 扇区化共同源 | [x] | `SignedSource`、`SignedSource.mass`、`SignedSource.charge`、`SignedSource.ofMassCharge`、`SignedSource.realizes_any_pair`、`SignedSource.realizes_any_ratio`、`SignedSource.no_ratio_constraint`、`SignedSource.counts_roundtrip`、`signed_source_flux` | `SectorSource` | 特征 ≠ 2（`2 ≠ 0`） |
| P3-8 | 三个扇区合流 | [x] | `sectorStrength`、`angularDensity`、`gravity_is_sectorStrength`、`uniform_density_strength`、`mass_is_sectorStrength`、`charge_is_sectorStrength`、`screenedDensity`、`nuclearStrength`、`nuclearStrength_eq_screenedCoupling`、`screenedDensity_zero`、`nuclearStrength_flux` | `SectorMerge` | `μ = 0` 时退回均匀密度 |

---

## 汇总

| 指标 | 值 |
| --- | --- |
| 已勾选 | 26 |
| 未决 | 0 |
| 登记模块 | 47 |
| 定理 | 291 |
| 登记代码行 | 5576 |

## 复核方式

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                          # 全项目构建
lake env lean ChecklistAudit.lean   # 对上表全部声明做 #check 与 #print axioms
```

`ChecklistAudit.lean` 的输出应满足：0 错误、无 `sorryAx`、axiom 足迹只有
`propext`、`Classical.choice`、`Quot.sound`。
