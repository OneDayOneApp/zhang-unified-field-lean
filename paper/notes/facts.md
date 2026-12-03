# 事实清单（所有章节必须以此为准）

> 写作前必读。任何数字、结论、定理名都必须能在本文件或仓库文件中找到依据。
> 不确定的，回原始文件核对；**不允许编造实验、数据、人物言论**。

## 0. 一句话定位

这不是“证明张祥前理论为真”的书，也不是“证伪”的书。它记录一件事：
**把这个理论里可以被数学固定下来的部分，交给机器逐条核验，看看哪些能站住、哪些站不住、站住的部分又意味着什么。**

## 1. 底本

- 张祥前《统一场论》第七版（整理修订本，中理排版新）。
- 仓库内排版稿：`tex/统一场论第7版.tex`（5,633 行，2,240 个内容块，1,994 处行内公式，423 个独立公式，31 张插图）。
- 原文结构：前言 + 四十四节，用“一，”“二，”……自行编号（不是“第 1 章第 2.2.1 节”）。
  旧文档里的 §2.2.1、§5.2、第 8/9/10 章是项目内部旧编号，**成书时不要使用**；
  引用原文请写“原文第二十四节《引力场和质量的定义方程》”这种形式。
- 原文关键段落位置（tex 行号，供检索）：
  - 前言 111–141
  - 九，螺旋运动规律 311–319
  - 十六，统一场论基本假设 467–491
  - 十九，三维圆柱状螺旋时空方程 651–777
  - 二十二，解释洛伦兹变换中的光速不变 1059–1589
  - 二十三，宇宙中四大场的笼统定义 1589–1671
  - 二十四，引力场和质量的定义方程 1671–2045
  - 二十五，统一场论动量公式 2045–2237
  - 二十六，统一场论动力学方程 2237–2319
  - 二十七，解释牛顿三大定理 2319–2377
  - 二十八，解释万有引力的本质 2377–2483
  - 三十一，电荷和电磁场 2803–3075
  - 三十六，运动电荷产生的磁场 3585–3645
  - 四十，从统一场论推导麦克斯韦方程 4325–4405

## 2. 形式化工程数字（准确）

| 项 | 值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | rev `0df444a360ea`（v4.33.1） |
| 登记模块 | 47 |
| 定理（theorem/lemma） | 291 |
| 定义 / 结构 | 125 |
| 登记代码行 | 5,576 |
| 清单条目 | 26 / 26 全部完成 |
| 审计声明 | 202 个 `#check` + 146 个 `#print axioms` |
| 构建 | `lake build` → 2886 jobs，退出码 0 |
| `sorry` / 自定义公理 | 0 / 0 |
| 公理足迹 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 项目内依赖边 | 1,385 条（349 节点），最长常量链 10 层 |

验证口径四句话：能编译；无 `sorry`/`admit`/自定义 `axiom`/`unsafe`/`opaque`/`@[extern]`；
每条关键定理 `#print axioms` 足迹只有三条标准公理；`ChecklistAudit.lean` 全部 `#check` 通过。

## 3. 转写约定（“翻译的十个小决定”，第三章用）

1. 矢量用三元组 `Vec3`，分量在实数（或一般域）上。
2. 光速取 `c = 1`（写作标量），但 `C`、`C₀` 当作**光速矢量**，模长为 c。
3. 质量用“位移线条数 / 立体角”定义：`geometricMass k count Ω = k * count / Ω`。
4. 引力场写成向内的 `gravity G m r x = -(G*m)/r³ · x`。
5. 库仑场写成 `coulombField q Ω ε r x = q/(Ω*ε*r³) · x`，`Ω` 取 4π。
6. 磁场取 `magneticField c v E = (1/c²) · v × E`。
7. 螺旋轴向取 z，固定半径 R、角速度 ω、轴向速度 h。
8. 洛伦兹推导额外假定：变换线性、正负两条光线各自保持、反向使用同一缩放系数。
9. 时间以长度为单位（`ct`），事件是 `(ct, x, y, z)`。
10. 分布用 Mathlib 的连续线性泛函；δ₀ 的配对约定是 `(div E)(φ) = -∫∇φ·E`。

## 4. 原文七处公式核算（正面结果）

| 原文位置 | 原文主张 | 机器核验结果 | 关键 Lean 声明 |
| --- | --- | --- | --- |
| 封面动量方程 | 静止动量 m₀C₀，运动动量 m(C−v)，两者模长相同 | 模长约束成立；去掉正交条件后质量化简式**不成立**，有反例 | `momentum_constraint`、`mass_relation`、`mass_relation_counterexample` |
| 十九节 | 圆柱螺旋轨迹 | 速率平方 = (Rω)²+h²；光速条件；弧长；弦长⟺光行距离 | `helix_speed_sq`、`helix_arcLength_at_light_speed`、`helix_chord_sq_eq_light_travel_sq_iff` |
| 二十二节 | 洛伦兹变换 | 线性+双向光速条件⇒变换形式；反向同系数⇒γ 唯一 = 1/√(1−β²) | `longitudinal_light_rays_and_origin`、`boostX_reciprocity_iff`、`lorentzGamma_unique` |
| 二十四节 | 质量与径向引力场由位移线计数定义 | 几何质量、径向引力、球面通量∝总计数 | `geometricMass`、`gravity_radial`、`gravity_flux_from_count` |
| 二十五/二十六节 | 动量的四项导数 | 统一求导公式；四个候选项在 SI 下量纲一致 | `movingMomentum_hasDerivAt`、`momentumTerms` |
| 三十六节 | B 与 v、E 的关系 | B ⟂ v、B ⟂ E；模长恒等式；共线时为零 | `magnetic_orthogonal`、`magnetic_normSq`、`magnetic_zero_of_collinear` |
| 二十四/三十一节 | 库仑场 | 球面通量 = q/ε | `coulomb_spherical_flux` |
| 二十六节 + 二十四节 | 第 9 章“核力场” = 引力场沿轨迹的变化率 | 静止轨迹为零；定半径运动 ∝ 速度、与径向正交 | `nuclearForce_at_rest`、`nuclearForce_constant_radius`、`nuclearForce_tangential` |
| 四十节 | 匀速运动电荷的麦克斯韦方程 | 四条无源方程在分母>0 区域成立 | `moving_fields_maxwell_at_derivatives` |

原文反例细节（第四章可用）：`C=(3,0,0)`、`v=(1,0,0)`、`c=3`、`m₀=2`、`m=3` 时，
`m₀²c² = 36`，而 `m²(c²−|v|²) = 72`。所以“模长相等”本身推不出 `m = m₀/√(1−v²/c²)`，
必须额外要求 `(C−v) ⟂ v`。

洛伦兹反例（第五章可用）：`β=0`、缩放系数取 2，时间样间隔从 1 变成 4。
“只保光速”允许任意公共缩放，必须外加“反向用同一个系数”才定出 γ。

## 5. 六条实质性结论（全书的“意外”）

> 这六条是形式化**真正新产生**的东西：原文里没有这些句子。

**N1 · 标量共同源锁死荷质比。**
若两个扇区共用同一个标量计数与同一个角测度，则两扇区强度之比只由耦合之比决定：
`strength_div_eq_coupling_div`、`charge_mass_ratio_universal`、`ratio_variation_needs_sector_data`。
即任意两个物体的电荷质量比相同。标量计数装不下独立的质量与电荷。

**N2 · 标量源装不下中性物质。**
`scalar_cannot_separate`：在标量源模型里“正质量 + 零电荷”无解（需电磁耦合与角测度非零）。
中子、原子整体正是这种情形。

**N3 · 仅凭运动数据不能预测场。**
`momentum_does_not_fix_electric_source`、`no_electric_predictor_from_momentum_data`。
同一组动量数据可配两种电荷，给出不同库仑场；任何只读“共同运动与质量数据”的预测函数都无法复现全部库仑场。
限定：它精确刻画的是**欠定性**，不是“理论为假”。

**N4 · 第 9 章候选场不能是核力。**
第 9 章把“引力场沿轨迹的变化率” D 当作核力场。标量耦合律把 §5.2 的核力项读成 `F = m·c·D`。
后果三条：
- `nuclearForce_at_rest`：静止轨迹上力为零；
- `nuclearForce_constant_radius`：定半径运动中 `F = m·c·(−Gm/r³)·v`，与速度成正比；
- `nuclearForce_tangential`、`no_radial_from_scalar_coupling`：与径向正交，绝不径向；
- `ansatz_depends_on_velocity`：场依赖试探体速度，不是静态外场。
对照 `nuclear_tangential_differs_from_yukawa`：所选吸引 Yukawa 模型径向力非零，差异不能靠调系数消除。

**N5 · 屏蔽不能由公理推出。**
`uniform_density_strength`：均匀角密度 ⇒ 源强度与半径无关；
`inverse_square_flux` ⇒ 球面通量与半径无关。
所以“短程”只能作为**独立边界条件**加进理论（`screening`、`screenedCoupling`）。

**N6 · 修复的代价是零预言。**
把标量计数换成两条带符号计数：质量取和、电荷取差（`SignedSource`）。
`realizes_any_pair`：任意 (m, q) 都能实现；`counts_roundtrip`：由 (m,q) 反解计数唯一（两参数恰好够）；
`no_ratio_constraint`：同一质量可配任意电荷，该共同源对 (m,q) 不施加任何约束。
修复可行，但不产生任何可检验的新关系。

## 6. 三扇区合流

源强度 = 耦合 × 角密度。

| 扇区 | 角密度 | 耦合 | 通量随半径 |
| --- | --- | --- | --- |
| 引力 | count/Ω（均匀） | G | 不变 |
| 电磁 | (count₊ − count₋)/Ω（带符号） | kq | 不变 |
| 核力 | ρ·e^{−μr}(1+μr)（屏蔽） | g | 指数衰减 |

- `inverse_square_flux`：一条反平方通量引理，四个扇区实例（引力、库仑、带符号、屏蔽）。
- `gravity_is_sectorStrength`、`mass_is_sectorStrength`、`charge_is_sectorStrength`、`nuclear_is_sectorStrength`。
- `screenedDensity_zero`：μ = 0 时屏蔽密度退回均匀密度，三扇区在代数上完全重合。
- 结论：**记账统一，不是参数统一**；没有共享参数把三扇区连起来，因此没有跨扇区预言。

## 7. 分布层（第十四章的核心）

目标：`div E = (q/ε)·δ₀`，等价于对任意检验函数 `∫ ∇φ·E = −(q/ε)·φ(0)`。

链条（每步都有 Lean 声明）：

1. 面积元 = 余因子向量：`EllipsoidArea.area_scaling`。
2. 椭球通量 = q/ε：`EllipsoidFlux.moving_charge_surface_flux`。
3. 曲面测度与换元：`SurfaceMeasure.integral_ellipsoidSurfaceMeasure`。
4. 电场分量 C¹、Fréchet 导数：`FieldSmooth.hasFDerivAt_fieldCoords`。
5. 散度为零（`fderiv` 的迹）：`FieldTrace.fderiv_trace_fieldCoords`。
6. 坐标搬运到 `Fin 3`：`FieldCoords`、`FieldBox.hasFDerivAt_fieldFin`。
7. 远离电荷的盒子零通量：`FieldBox.flux_zero_of_box_away_from_charge`。
8. 散度分解与弱形式：`FieldWeak.div_smul_field`、`FieldWeak.weak_divergence_free_off_charge`。
9. 紧支撑推广（帽 → 单位分解 → 覆盖 → 拼装）：`Cutoff`、`GridPartition.sum_gridPsi3_eq_one`、`FieldCover`、`FieldCompact2.weak_divergence_free_off_charge_compact`。
10. 定系数：`GaussCoefficient.grad_dot_field_integral`，结论 `∫∇φ·E = −(4πk/(1−β²))φ(0)`。
11. 取 `k = q(1−β²)/(4πε)` 得 `−(q/ε)φ(0)`，即 `div E = (q/ε)δ₀`。
12. δ 源实例化：`MaxwellSource.ampere_maxwell_delta_source`，得 `curl B = ∂ₜE + β(q/ε)δ₀`。

定系数路线（用大白话讲）：令 `s = √(1−β²)`，`T = diag(1,s,s)`，则椭球核 `E(x) = k x/‖Tx‖³`。
做换元 `u = T x`，各向异性核变成标准库仑核，雅可比 `det T = s²`；再用极坐标 + 径向微积分基本定理，
球面积分给出 4π。于是 `∫∇φ·E = −(4πk/s²)φ(0)`。
这是一个“把歪掉的尺子掰直”的故事：所有椭圆都可以被一个线性拉伸拉回圆。

技术要点：`δ₀` 本身不神秘——它只是“配对时只取 φ(0)”这件事的名字。

## 8. 三条判据（第十六章）

| 判据 | 结论 | 依据 |
| --- | --- | --- |
| ① 有没有自洽的共同源？ | 有，但需要扇区结构 + 屏蔽边界条件，且不减少自由参数 | N5、N6、三扇区合流 |
| ② 能不能推出各场方程？ | 能：通量形式与分布形式都已完成 | 分布层全链 |
| ③ 有没有与标准理论可区分的新预言？ | 没有：已证内容与标准电动力学、牛顿引力同构；连 (m,q) 之间都没有约束 | N6、正面核算 |

第 ③ 条是要害，也是全书诚实的落点：形式化把“理论是否存在”从哲学争论变成可判定的命题，
而当前判定是“作为数学结构存在，作为有新预言的物理理论不存在”。

## 9. 形式化不主张什么（第十六章）

- 不主张理论为真；形式化不触及物理实在，全部结论都是“在这套编码下成立”。
- 不主张理论为假；N1–N6 打掉的是若干**读法**（标量共同源、第 9 章场作为核力），不是整本书。
- 不主张转写无误；定义是选择，原文歧义处只固定一种读法。
- 不主张这是同行评议；这是单次形式化工程的可复现记录。

## 10. 可引用的原文短句（成书时请核对 tex 原文）

- 二十四节：“物体 o 点在周围空间中产生的引力场和质量，是周围空间以矢量光速、以圆柱状螺旋式向四周发散运动的程度。”
- 二十四节：`A₀ = −(Δn/Δs) R/R`、`m₀ = Δn/ΔΩ`、`m₀ = n/4π`。
- 二十八节：`A = −G m' r/r³`、`F = −G m' m r/r³`。
- 三十六节：`B = v × E/c²`。
- 二十六节：“mdC/dt 这项力在统一场论中认为是核力”。
- 二十三节：“物理上四大场合在一起就是以圆柱状螺旋式运动的空间。”

引用时只摘 1–2 句，并用“用大白话说就是……”翻译。
