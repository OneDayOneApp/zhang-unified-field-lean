# 张祥前《统一场论》的 Lean 4 形式化

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean-toolchain)

[**中文**](README.md) | [English](README.en.md)

以[第 7 版整理修订本](https://zhangxiangqian.me/files/统一场论（中理排版新）.pdf)为底本，用 Lean 4 + Mathlib 逐条转写并验证。

> **通俗读物**：面向普通读者的《空间的雨——给一个统一场论做机器体检》（[paper/空间的雨——统一场论形式化通俗读本.pdf](paper/空间的雨——统一场论形式化通俗读本.pdf)）。
> 16 章，从故事讲起，不需要数学基础；技术细节收在灰色“技术注”里，可跳过。
> **在线阅读**：<https://itongxiaojun.github.io/zhang-unified-field-lean/>

## 证明完成度

**清单 26 / 26 全部证毕；无 `sorry`、无 `axiom`、无未证假设。**

| 维度 | 数值 |
| --- | --- |
| 清单条目 | **26 / 26（100%）** |
| 分节完成 | P1 动量与力 5/5 · P2 场与源 13/13 · P3 共同假设 8/8 |
| 登记模块 | 47 |
| 定理 | 291 |
| 定义 / 结构 | 125 |
| 登记代码行 | 5576 |
| 审计声明 | 202 个（`#check`）＋ 146 个（`#print axioms`） |
| 构建 | `lake build` → 2886 jobs，退出码 0 |
| `sorry` | 0 |
| 公理足迹 | 仅 `propext` / `Classical.choice` / `Quot.sound` |
| 复核 | `lake build` 与 `lake env lean ChecklistAudit.lean` 两条命令 |

分项完成度（按 P2-13 的 21 个子问题计）：

| 层 | 子问题 | 完成 |
| --- | --- | --- |
| 几何层（面积元、法向、面积因子） | 5 | 5 |
| 测度层（真测度、换元、可积性） | 3 | 3 |
| 通量层（面积分桥接、`q/ε`） | 2 | 2 |
| 微分层（C¹、散度、坐标搬运、盒零通量） | 4 | 4 |
| 弱形式层（紧支撑推广、网格单位分解） | 3 | 3 |
| 定系数层（极坐标、线性换元、库仑核） | 3 | 3 |
| 实例化层（无源 / δ 源安培–麦克斯韦） | 2 | 2 |
| 合计 | 21 | **21** |

一句话：**这个理论能被形式化的部分全部证完了**——包括最初判定为“受限于基础库”的分布形式高斯定律与 δ 源法拉第–安培关系。


本文件是**唯一的总文档**：范围与方法、现状、原文公式核算、六条实质性结论、三扇区合流、逐条清单与复现方式都在这里。逐条可核验索引（每条对应的 Lean 声明、文件与前提）见 [CHECKLIST.md](CHECKLIST.md)。

目录：0 一句话结论 · 1 范围与方法 · 2 现状 · 3 原文公式核算 · 4 六条实质性结论 · 5 三扇区合流 · 6 逐条清单 · 7 已完成的 P2-13 · 8 本文档不主张什么 · 9 三条判据 · 10 复现与继续 · 11 依赖地图 · 12 结语 · 13 许可。

P2-13 的完整分解与完成度见 [P2-13.md](P2-13.md)。整张依赖地图（自下而上、树形，从公设到总判定）见 [§11](#11-依赖地图从公设到总判定)。

---

## 0. 一句话结论

以第 7 版整理修订本为底本的转写**自洽、可编译、无未证假设**；原文的定量公式在形式化中都能被复现，但复现出来的内容**与标准电动力学、牛顿引力同构**，没有产生任何与标准理论可区分的新预言。理论特有的“统一”主张，在形式化之后只剩一个很弱的形式：**一套源强度代数，三条密度律**。

分布形式的电高斯定律与法拉第定律也已证毕：`div E = (q/ε)δ₀`（`GaussCoefficient.grad_dot_field_integral`），并以分布为模实例化了 δ 源安培–麦克斯韦（`MaxwellSource.ampere_maxwell_delta_source`）。清单 26/26 全部关闭。

---

## 1. 范围与方法

### 1.1 底本

张祥前《统一场论》第 7 版整理修订本（中理排版新）。仓库内副本：[source/统一场论第7版.docx](source/统一场论第7版.docx)（版权归作者所有，仅用于本项目的转写与核验；作者或权利人要求即移除）。转写范围：封面动量方程、§2.2.1 螺旋轨迹、第 2 章洛伦兹变换、§3.1–3.2 质量与引力场、§5.2 动量导数四项、第 8 章磁场、第 9 章“核力场”、第 10 章匀速运动电荷与库仑场。

### 1.2 工具链

| 项目 | 值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib`，rev `0df444a360ea`（v4.33.1） |
| 构建 | `lake build` → `Build completed successfully (2886 jobs)`，退出码 0 |
| 语言设置 | `autoImplicit false`（`UnifiedField.lean`） |
| CI | GitHub Actions：`lean-action` 构建 + `ChecklistAudit.lean` 公理审计 |

### 1.3 验证口径

本文档中“已证”指同时满足以下四条：

1. `lake build` 全项目通过（29 个登记模块，全部在 `defaultTargets` 内）；
2. 源码中不存在 `sorry`、`admit`、自定义 `axiom`、`unsafe`、`opaque`、`@[extern]`；
3. 对每条关键定理执行 `#print axioms`，足迹只有 `propext`、`Classical.choice`、`Quot.sound` 三条 Lean 标准公理；
4. 名称可复现：[ChecklistAudit.lean](ChecklistAudit.lean) 对 README 中出现的全部标识符执行 `#check` 与 `#print axioms`，0 错误。

### 1.4 一个必须声明的上限

形式化保证的是：**在这套编码下，从这些定义出发，结论成立**。它不保证编码忠实于原文。把 `gravity` 写成 `−Gm/r³·x`、把 `C` 当作光速矢量、取 `fullAngle = 4π`、约定 `c = 1` 等，都是转写选择。原文若有歧义，形式化只能固定其中一种读法。

---

## 2. 现状

### 2.1 总量

| 指标 | 数值 |
| --- | --- |
| 已登记模块 | 47 |
| 已登记代码行 | 5576 |
| 定理 | 291 |
| 定义/结构 | 125 |
| 清单已勾选 | 26 |
| 清单未决 | 0 |

### 2.2 模块清单

| 模块 | 定理 | 主题 |
| --- | --- | --- |
| `UnifiedField` | 25 | 原文公式的忠实转写：动量约束、螺旋、引力、电磁、洛伦兹 |
| `FieldChecks` | 9 | §5.2 四候选、固体角密度、四条无源麦克斯韦 |
| `MovingFieldCalculus` | 5 | 匀速运动电荷的空间/时间导数 |
| `MovingChargeIntegrability` | 4 | 逆平方界、局部可积、与测试函数配对 |
| `GravityCalculus` | 3 | 第 9 章引力场沿轨迹的导数 |
| `HelixCalculus` | 5 | 螺旋弧长与光速条件 |
| `HelixSourceChecks` | 3 | 螺旋够不到轴线/球冠 |
| `MovingChargeFlux` | 3 | 椭球余因子面积向量与通量 |
| `PointChargeSource` | 2 | 狄拉克源与弱连续性 |
| `MaxwellSourceReduction` | 2 | 分布可用的线性代数化简 |
| `SolidAngleMeasure` | 2 | 球面测度上的通量积分 |
| `InertialForceChecks` | 2 | 惯性项与牛顿引力的符号 |
| `NuclearFieldChecks` | 2 | 第 9 章“核力猜想”的两条推论 |
| `NuclearComparison` | 2 | 与静态 Yukawa 模型的对比 |
| `CommonSourceChecks` | 1 | 不可唯一预测的反例 |
| `LorentzReal` | 2 | 实数域上的 γ 唯一性 |
| `MomentumCalculus` | 1 | 动量四项的统一求导 |
| `CommonSourceLaw` | 7 | 共同源代数与共同通量核 |
| `SectorSource` | 8 | 带符号计数：m 与 q 独立 |
| `NuclearCoupling` | 8 | 核力标量耦合律及其后果 |
| `NuclearSource` | 7 | 屏蔽径向源的四条特征 |
| `SectorMerge` | 8 | 三扇区合流为“耦合 × 角密度” |
| `Vec3Calculus` | 0 | 向量分量求导的辅助定义 |
| `StreamlineFamily` | 6 | 流线族：方向、权重、计数测度；方向惰性 |
| `EllipsoidArea` | 7 | 椭球参数化面积元 = 余因子向量 |
| `EllipsoidFlux` | 10 | 面积因子导出通量 `∫(E·n)·面积因子 = q/ε` |
| `SurfaceMeasure` | 7 | 曲面测度与换元定理 |
| `BoxFlux` | 1 | 无散场在盒子上的零通量 |
| `FieldSmooth` | 10 | 电场分量的连续性、C¹ 与 Fréchet 导数 |
| `FieldTrace` | 10 | 电场散度为零：`fderiv` 的迹 |
| `FieldCoords` | 4 | 坐标搬运 `Coords3⇄Fin 3→ℝ`，`fieldFin` |
| `FieldBox` | 7 | `fderiv` 搬运、`Fin 3` 坐标散度为零、远离电荷盒子的零通量 |
| `FieldWeak` | 4 | 散度分解与弱形式：`∫ ∇φ·E = 0`（电荷之外的盒子） |
| `MaxwellVacuum` | 2 | 实例化 `MaxwellSourceReduction`：电荷之外 `curl B = ∂ₜE` |
| `BoxShell` | 2 | 盒壳的阶梯分解（六砖块覆盖），切壳的地基 |
| `Cutoff` | 4 | 一维光滑帽与网格单位分解（弱形式推广的入口） |
| `GridPartition` | 9 | 三维乘积单位分解：支撑、光滑性、求和为 1 |
| `Bump` | 5 | 盒子上的光滑 bump（F3 的零件） |
| `FieldCover` | 3 | 紧集的正管状邻域 + 网格参数构造 |
| `FieldCompact` | 6 | 连续性、可积性，以及网格单元的坐标/盒/非零刻画 |
| `FieldCompact2` | 3 | **弱形式推广到任意紧支撑**：`∫ ∇φ·E = 0` |
| `CoulombPrep` | 9 | 极坐标分解、球面面积 `4π`、径向 FTC |
| `GaussDelta` | 11 | 线性换元 `diag(1,s,s)`、`det = s²`、`Q = ‖Tx‖²`、换元公式 |
| `CoulombEuclid` | 18 | `EuclideanSpace` 上的各向同性库仑系数 `∫∇ψ·(y/‖y‖³) = −4πψ(0)` |
| `EuclidTransport` | 11 | `Fin 3 → ℝ` 与 `EuclideanSpace` 之间的测度保持传输 |
| `GaussCoefficient` | 22 | **定系数主定理**：`∫∇φ·E = −(4πk/(1−β²))φ(0)` |
| `MaxwellSource` | 10 | δ 源实例化：`curl B = ∂ₜE + β(q/ε)δ₀` |

---

## 3. 原文公式核算

下表记录原文公式、已证明的结论及其前提。

| 原文位置 | 公式或主张 | Lean 定义和定理 | 前提及范围 |
| --- | --- | --- | --- |
| 封面动量方程 | 静止动量为 m₀C₀，运动动量为 m(C−v)，两者模长相同 | `MomentumModel`、`momentum_constraint`、`mass_relation` | C₀ 和 C 分别用于静止和运动情形。质量化简式额外要求 (C−v) 与 v 正交，`mass_relation_counterexample` 检查了缺少该条件的情形。 |
| §2.2.1 | 圆柱螺旋轨迹 | `helix`、`helix_hasDerivAt`、`helix_arcLength_at_light_speed`、`helix_chord_sq_eq_light_travel_sq_iff` | 固定半径 R、角速度 ω 和轴向速度 h。速率为 c 要求 (Rω)²+h²=c²。弧长按 t≥0 解释。 |
| 第 2 章洛伦兹变换 | 从沿 x 轴的光速关系和相对运动写出坐标变换 | `longitudinal_light_rays_and_origin`、`boostX_reciprocity_iff`、`boostX_preserves_all_intervals_iff`、`lorentzGamma_unique` | 原点重合并假定线性，正负两条光线分别保持。反向使用同一缩放系数是定出归一化的额外条件。对 β 的绝对值 < 1，正缩放系数唯一且等于 1/√(1−β²)。 |
| §3.1–3.2 | 由位移线计数定义质量和径向引力场 | `geometricMass`、`gravity_geometric`、`gravity_radial`、`gravity_flux_from_count` | 半径和所用立体角非零。球通量用球面积乘恒定的法向分量。 |
| §5.2 | 运动动量的四项导数 | `movingMomentum_hasDerivAt` | m、C、v 在同一考察时刻可微。各项的物理对应需要独立的场模型。 |
| 第 8 章及 §10.1 | 磁场叉积关系和库仑场 | `magneticField`、`magnetic_orthogonal`、`magnetic_normSq`、`coulomb_spherical_flux` | 磁场公式使用同一参考系中的速度和运动情形电场，物理解释要求 c>0。静电通量要求半径、介电常数和全立体角非零。 |
| 第 9 章 | 固定质量时沿轨迹的引力场变化率 | `euclideanRadius_hasDerivAt`、`gravityEuclidean_hasDerivAt` | 轨迹可微且考察位置远离原点。将导数解释为核力场仍是物理猜想。 |

### 3.1 核算结果

| 原文位置 | 核算结果 |
| --- | --- |
| 封面动量方程 | 模长约束成立；去掉正交条件后质量化简式**不成立**，Lean 给出反例 |
| §2.2.1 螺旋 | 速率平方、光速条件、弧长、弦长与光行距离的等价条件 |
| 第 2 章洛伦兹 | 线性 + 双向光速条件 ⇒ 变换形式；反向同缩放系数 ⇒ γ 唯一，等于 `1/√(1−β²)` |
| §3.1–3.2 质量与引力 | 几何质量、径向引力、球面通量与总计数成正比 |
| §5.2 动量四项 | 统一求导公式；四个候选项在 SI 下量纲一致 |
| 第 8 章磁场 | 与 v、E 均正交；模长恒等式；共线时为零 |
| 第 9 章核力场 | 静止轨迹为零；定半径运动 ∝ 速度 |
| 第 10 章库仑场 | 球面通量为 `q/ε`；匀速运动电荷满足四条无源麦克斯韦方程 |

### 3.2 运动学与变换

`longitudinal_light_rays_and_origin`、`boostX_preserves_all_intervals_iff`、`boostX_reciprocity_iff`、`light_rays_do_not_fix_scale`（说明“仅保光速”允许任意共同缩放，必须外加反向同系数条件）、`lorentzGamma_unique`。

### 3.3 场与源

位移线密度的充要条件（`common_density_iff`）、均匀密度的平均值定理（`uniform_angular_density_average`）、总计数不足以定局部密度（`total_count_does_not_imply_uniform`）、引力通量、库仑通量、椭球电通量 `q/ε` 与磁通零、匀速运动电荷的四条无源麦克斯韦方程（`moving_fields_maxwell_at_derivatives`）。

### 3.4 分布与可积性

移动点电荷的狄拉克源作用与弱连续性（`moving_charge_weak_continuity`）；亚光速移动电荷电场分量的逆平方界、电场与磁场各分量的局部可积性、以及电场分量与连续紧支撑测试函数的可积配对；“化简适用于分布”的模层面代数（`ampere_from_gauss_for_translation`、`magnetic_gauss_from_longitudinal_faraday`）。

---

## 4. 六条实质性结论

前五条是负面或边界结论，第六条是代价。它们比“公式核算”更重要，因为它们是形式化**真正产生**的东西——原文里没有这些句子。

### N1 · 标量共同源锁死电荷质量比

**定理**：`strength_div_eq_coupling_div`、`charge_mass_ratio_universal`、`ratio_variation_needs_sector_data`。

若两个扇区共用**同一个标量计数**与**同一个角测度**，则两扇区的强度之比只由耦合之比决定，与计数、角测度都无关。于是任意两个物体的电荷质量比相同。即：标量计数无法同时容纳独立的质量与电荷。

### N2 · 标量源装不下中性物质

**定理**：`scalar_cannot_separate`。

在标量源模型中，“正质量 + 零电荷”无解（需电磁耦合与角测度非零）。这正是中子、原子整体所处的情形。所以标量读法不是“还没做完”，而是与最基本的观测形态冲突。

### N3 · 仅凭运动数据不能预测场

**定理**：`momentum_does_not_fix_electric_source`、`no_electric_predictor_from_momentum_data`。

同一组动量数据可以配两种电荷，给出不同的库仑场；任何只读取共同运动与质量数据的预测函数，都无法复现模型允许的全部库仑场。

**限定**：这条的力度取决于“共同数据”签名的选取。场依赖电荷而签名里没有电荷，所以“预测不出”几乎是必然的。它精确刻画的是**欠定性**，不是“理论为假”。

### N4 · 第 9 章候选场不能是核力

**定理**：`no_radial_from_scalar_coupling`、`ansatz_depends_on_velocity`、`nuclear_tangential_differs_from_yukawa`、`nuclearForce_constant_radius`。

第 9 章把“引力场沿轨迹的变化率”当作核力场。核力扇区的标量耦合律是唯一的：把 §5.2 的核力项 `m·Ċ` 读成 `m·c·D`，即 `F = m·c·D`。由此得到三重后果：

- 定半径运动中力与**径向正交**（纯切向）；
- 力与**速度成正比**（`F = m·c·(−Gm/r³)·v`）；
- 该场**依赖试探体速度**，因此不是任何静态外场（同一位置、两个速度给出不同场）。

三条都与核力的观测特征（径向、吸引、短程、近静态）相反。这不是“系数没配好”，而是该场在任何标量耦合下都注定如此。

### N5 · 屏蔽不能由公理推出

**定理**：`uniform_density_strength`、`inverse_square_flux`。

§3.2 用**均匀**角密度定义质量，均匀密度使源强度与半径无关，从而球面通量与半径无关。所以“短程”不可能从均匀密度推出：它必须作为一条**独立的边界条件**加进理论。

### N6 · 修复的代价是零预言

**定理**：`realizes_any_pair`、`counts_roundtrip`、`no_ratio_constraint`。

把标量计数换成两条带符号计数（质量取和、电荷取差）后，质量与电荷恢复独立：任意 `(m, q)` 都可实现，由 `(m, q)` 反解计数唯一，所以恰好两个参数、两个就够。但同一质量可以配任意电荷（0 与 1 都给得出来）：这个共同源**对 `(m, q)` 不施加任何约束**。

结论：修复是可行的，但它是“多给一个自由度换回独立性”，**没有产生任何可检验的新关系**。

---

## 5. 三扇区合流：统一的最终形态

形式化把三个扇区的源强度压成同一个式子：

```
源强度 = 耦合 × 角密度
```

| 扇区 | 角密度 | 耦合 | 通量随半径 |
| --- | --- | --- | --- |
| 引力 | `count / Ω`（§3.2 均匀） | `G` | 不变 |
| 电磁 | `(count₊ ∓ count₋) / Ω`（带符号） | 对应耦合 | 不变 |
| 核力 | `ρ · e^{-μr} · (1 + μr)`（屏蔽） | `g` | 指数衰减 |

**共同的部分**：同一代数形式、同一条反平方通量核（`inverse_square_flux`）、同一套“计数/角测度”语言。

**不同的部分**：密度律。其中核力的屏蔽密度是额外输入；`screenedDensity_zero` 证明 `μ = 0` 时它退回常密度，于是三扇区在代数上完全重合。

**因此**：这个理论的“统一”在形式化层面成立，但它的内容是**记账统一**，不是**参数统一**。没有任何一个共享参数把三扇区连起来，所以也没有跨扇区的预言。

---

## 6. 逐条清单

### P1 · 动量导数与力（5/5）

- [x] 在同一参考系内定义 §5.2 的四个带符号候选项。以 SI 为例，质量变化率乘速度与质量乘加速度的单位均为 N。磁场 B 的单位为 T，和候选力作比较时使用 q(v×B)。
- [x] 电场力对应条件。对非零电荷，候选项等于 qE 当且仅当 E=(ṁ/q)C。
- [x] 磁场力对应的必要条件。速度非零时，它与 q(v×B) 相等要求 ṁ=0。ṁ=0 时两个质量变化项均消失，v=0 时磁力候选项为零。
- [x] 惯性项与牛顿引力的符号。非零质量时，−ma 与 mg 抵消当且仅当 a=g，直接相等则要求 a=−g。两者使用同一参考系及同一测试质量。
- [x] **核力耦合律及其后果**。标量耦合律 `F = m·c·D` 把 §5.2 的核力项接到第 9 章的场上（等价于把质量变化率取成 `c·D`，`c` 承担 m/s³ 到 N 的量纲转换）。由此：静止轨迹上力为零；定半径运动中力与速度成正比、且与径向正交；因此标量耦合不可能把第 9 章的场变成径向力，径向吸引力需要非标量耦合。见 `NuclearCoupling.lean`。结论是负面的，但耦合律本身已确定。

### P2 · 场与源（12/13）

- [x] **位移线密度**。两角域有共同密度的充要条件是计数与立体角成比例。对给定角测度，几乎处处恒定的密度等于总计数除以总立体角。两块等角域的计数可为 1 和 3，故总计数不足以确定局部密度。
- [x] **引力通量**。对给定的球面测度及其总面积，用实积分证明通量公式。
- [x] **均匀运动电荷**。取 c=1，把第 10 章公式写成相对坐标中的椭球分母形式，公共常数吸收到 k。对于原文的 SI 电场归一化，k 对应 q(1−β²)/(4πε₀)。验证空间偏导与实验室时间导数，在分母为正的区域核对四条无源麦克斯韦方程。
- [x] **核力猜想**。显式声明第 9 章的对应假设，证明它对静止轨迹预言零场，对定半径运动预言一个与轨迹速度成比例的场。
- [x] 固定非零圆柱半径的单条螺旋无法到达轴线，也无法到达横向半径小于该半径的球冠。
- [x] **流线族**。把位移线显式化为有限个方向单元（方向标记、立体角、权重），单元计数 = 权重 × 立体角，族计数测度取单元计数之和。均匀权重导出 §3.2 的质量 `k·ρ`；族诱导场的球面通量恰为 `−fullAngle·G·k·总计数`，只依赖总计数。两项负面检查：方向标记不进入任何结果（改变方向不改变质量与场），非均匀权重时整族不存在共同角密度。见 `StreamlineFamily.lean`。
- [x] 定义移动点电荷和纵向电流的狄拉克源作用，验证电荷连续性的弱形式。电荷系数为 q，电流系数为 qβ，测试函数在时间端点消失时配对积分为零。
- [x] 在参考球的面积测度上使用缩放映射的余因子面积向量，验证移动椭球电通量为 q/ε₀、磁通量为零，且结果与参考球半径无关。
- [x] 验证适用于分布导数的线性代数化简。对匀速平移且 B=β eₓ×E 的模型，电高斯定律和 J=βρ 推出安培–麦克斯韦方程；法拉第定律的纵向分量推出磁高斯定律。
- [x] 对亚光速移动点电荷，在三维相对空间的 Lebesgue 测度下证明电场分量的逆平方界、电场和磁场的局部可积性，并验证电场分量可与连续紧支撑测试函数配对。见 `MovingChargeIntegrability.lean`。
- [x] 在正半径的定半径切向运动中，第 9 章候选场的径向分量为零，所选静态吸引 Yukawa 模型的径向力非零。标量转换系数无法消除这一差异。
- [x] **独立核力源与边界条件**。构造带指数屏蔽的径向源：场为 `-(coupling·e^{-μr}·(1+μr))/r³ · x`。逐条验证：纯径向（叉积为零）、吸引（径向分量为负）、静态（只依赖位置）、短程（每前进一个单位距离，源强度至多乘 `2e^{-μ}`）；径向分量与对照模型 `yukawaRadialForce` 逐点相等，球面通量沿用同一几何核。代价：屏蔽因子 `e^{-μr}` 是一条独立边界条件，不能由均匀角密度推出。见 `NuclearSource.lean`。
- [x] 分布形式的电高斯定律与法拉第定律。**全部完成**：面积元 = 余因子向量（`EllipsoidArea.area_scaling`）；椭球通量 `q/ε`（`EllipsoidFlux.moving_charge_surface_flux`）；曲面测度与换元（`SurfaceMeasure.integral_ellipsoidSurfaceMeasure`）；散度为零（`FieldTrace.fderiv_trace_fieldCoords`）；远离电荷的盒子零通量（`FieldBox.flux_zero_of_box_away_from_charge`）；弱形式推广到任意紧支撑（`FieldCompact2.weak_divergence_free_off_charge_compact`，即 `div E` 支撑在原点）；**定系数**（`GaussCoefficient.grad_dot_field_integral`：用线性换元 `diag(1,s,s)` 把各向异性核精确归约到库仑核，在 `EuclideanSpace` 上用极坐标 + 微积分基本定理算出 `∫∇φ·E = −(4πk/(1−β²))φ(0)`，取 `k = q(1−β²)/(4πε)` 得 `−(q/ε)φ(0)`，即 `div E = (q/ε)δ₀`）；**δ 源实例化**（`MaxwellSource.ampere_maxwell_delta_source`：取分布模 `M = 𝓓'(ℝ³)`、`ρ = (q/ε)δ₀`，得到 `curl B = ∂ₜE + β(q/ε)δ₀`）。详见 [P2-13.md](P2-13.md)。

### P3 · 共同假设及其局限（8/8）

- [x] **共同运动模型与电荷的独立性**。动量模型只约束光速度、物体速度和质量。Lean 给出相同动量数据配两种电荷的反例，两者的库仑场不同。
- [x] **不可唯一预测**。在测试点和静电常数固定时，Lean 证明任何只读取共同运动和质量数据的预测函数，都无法复现现有模型允许的全部库仑场。
- [x] **记录场的额外输入**。当前引力场需要质量或角域计数，电磁场需要电荷和参考系，核力候选需要指定轨迹及第 9 章的对应假设。
- [x] **共同源的代数形式**。把 §3.2 的质量与 §10.1 的电荷写成同一形状“源强度 = 耦合 × 计数 / 角测度”，§3.2 的几何质量就是该强度的实例。
- [x] **共同的几何核**。一条反平方通量引理同时给出引力通量 −fullAngle·G·m 与库仑通量 q/ε，两个扇区共用一个证明。见 `CommonSourceLaw.lean`。
- [x] **标量计数的代价**。若两扇区共用同一标量计数与角测度，则两扇区强度之比只由耦合之比决定，与计数和角测度都无关；因此一个标量计数无法同时容纳独立的质量与电荷。要容纳二者，共同源必须按扇区分辨，这正是 `no_electric_predictor_from_momentum_data` 所要求的额外输入。
- [x] **扇区化共同源**。把计数拆成两条带符号的位移线族：质量取两条计数之和，电荷取两条计数之差。任意一对 `(m, q)` 都能实现，任意电荷质量比都能实现；由 `(m, q)` 反解出的计数唯一，所以扇区化恰好需要两个参数、两个就够。标量源被证明做不到这一点（零电荷配正质量无解）。两条通量定律保持不变。见 `SectorSource.lean`。
- [x] **三个扇区合流**。每个扇区的源强度都写成 `耦合 × 角密度`：引力用 §3.2 的计数密度，电磁用带符号计数密度，核力用屏蔽密度 `ρ·e^{-μr}·(1+μr)`。同一代数、三条密度律；屏蔽密度在 `μ=0` 时退回均匀密度，于是“引力与电磁的通量与半径无关”和“核力短程”只差这一条密度律。球的通量仍出自同一个几何核（κ 换成屏蔽值）。见 `SectorMerge.lean`。

---

## 7. 已完成的 P2-13 · 分布形式的电高斯定律与法拉第定律

目标：证明 `div E = (q/ε)·δ₀` 的分布形式——等价地，对任意检验函数 `∫ ∇φ·E = −(q/ε)·φ(0)`——
并由此实例化 `MaxwellSourceReduction`，得到法拉第–安培关系。
负号来自分部积分约定 `(div E)(φ) = −∫∇φ·E`；`δ₀` 本身是正号（核对见 [G2.md](G2.md) §1.3）。

| 子项 | 状态 | 关键声明 |
| --- | --- | --- |
| (a) 椭球面积元 = 余因子向量 | ✅ | `EllipsoidArea.area_scaling` |
| (a) 面积分桥接 `∫(E·n)·面积因子 = q/ε` | ✅ | `EllipsoidFlux.moving_charge_surface_flux` |
| (a) 曲面测度与换元定理 | ✅ | `SurfaceMeasure.integral_ellipsoidSurfaceMeasure` |
| (b) 电场分量 C¹ 与 `HasFDerivAt` | ✅ | `FieldSmooth.hasFDerivAt_fieldCoords` |
| (b) 散度为零（坐标形式） | ✅ | `FieldTrace.fderiv_trace_fieldCoords` |
| (b) 坐标与 `fderiv` 搬运到 `Fin 3` | ✅ | `FieldCoords`、`FieldBox.hasFDerivAt_fieldFin` |
| (b) 远离电荷的盒子零通量 | ✅ | `FieldBox.flux_zero_of_box_away_from_charge` |
| (d) 散度分解 `div(φE) = φ·div E + ∇φ·E` | ✅ | `FieldWeak.div_smul_field` |
| (d) 电荷之外的弱形式 `∫ ∇φ·E = 0` | ✅ | `FieldWeak.weak_divergence_free_off_charge` |
| (d) 无源安培–麦克斯韦 | ✅ | `MaxwellVacuum.ampere_maxwell_off_charge` |
| (c) 紧集的正管状邻域 + 网格参数 | ✅ | `FieldCover.exists_cthickening_Qsq_pos`、`exists_grid_parameters` |
| (c) 三维乘积单位分解 | ✅ | `GridPartition.sum_gridPsi3_eq_one` |
| (c) 被积函数的连续与可积 | ✅ | `FieldCompact.integrable_deriv_mul_field` |
| (c) 弱形式推广到任意紧支撑 | ✅ | `FieldCompact2.weak_divergence_free_off_charge_compact` |
| (c) 极坐标分解 / 球面面积 4π / 径向 FTC | ✅ | `CoulombPrep` |
| (c) 线性换元与 `Q = ‖Tx‖²` | ✅ | `GaussDelta`（`Tmap`、`Tmap_det`、`fieldFin_eq_sqrt_sum`） |
| (c) 各向同性库仑系数 | ✅ | `CoulombEuclid.coulomb_laplacian_euclid` |
| (c) `Fin 3 → ℝ` ↔ `EuclideanSpace` 传输 | ✅ | `EuclidTransport.integral_fin_to_euclid` |
| (c) **定系数主定理** | ✅ | `GaussCoefficient.grad_dot_field_integral` |
| (d) **δ 源实例化** | ✅ | `MaxwellSource.ampere_maxwell_delta_source` |

**关键一步（定系数）的路线**：取 `s = √(1−β²)`、`T = diag(1,s,s)`（`det T = s²`），
则 `Q(x) = ‖T x‖²`、`E(x) = k x/‖Tx‖³`。令 `u = T x`，则

```
∫ ∇φ·E dx = (1/s²) ∫ ∇(φ∘T⁻¹)(u)·(k u/‖u‖³) du = −(4πk/s²)·φ(0)
```

其中最后一步是各向同性库仑核：用极坐标分解、径向的微积分基本定理与球面面积 `4π` 算出。
取 `k = q(1−β²)/(4πε)` 即得 `−(q/ε)φ(0)`，也就是 `div E = (q/ε)δ₀`。

**分布层**：取 `M = 𝓓'(ℝ³)`（Mathlib 的 `Distribution` 本身是连续线性泛函，自带模结构），
`ρ = (q/ε)δ₀`，则 `MaxwellSourceReduction.ampere_from_gauss_for_translation` 给出
`curl B = ∂ₜE + β(q/ε)δ₀`。

---

## 8. 本文档不主张什么

- **不主张理论为真**。形式化不触及物理实在；全部结论都是“在此编码下成立”。
- **不主张理论为假**。N1–N6 打掉的是若干**读法**（标量共同源、第 9 章场作为核力），不是整本书。
- **不主张转写无误**。定义是选择；原文歧义处只能固定一种读法。
- **不主张这是同行评议**。这是单次形式化工程的可复现记录。

---

## 9. 判定“理论是否存在”的三条判据

形式化把这个模糊问题拆成了三个可判定的子问题：

| 判据 | 现状 |
| --- | --- |
| 1. 是否有自洽的共同源？ | **有**，但需要扇区结构与屏蔽边界条件（N5），且不减少自由参数（N6） |
| 2. 是否能推出各场方程？ | **是**：通量形式与分布形式都已完成（P2-13 已闭环） |
| 3. 是否有与标准理论可区分的预言？ | **没有**。已证内容与标准电动力学、引力同构；`no_ratio_constraint` 说明连 `(m, q)` 之间都没有约束 |

第 3 条是“存在”作为物理理论的关键。要改变它，只能在现有公理之外增加新内容——而任何新内容都会立刻被追问“凭什么”，这正是形式化无法代替的部分。

---

## 10. 复现与继续

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                          # 期望：Build completed successfully
lake env lean ChecklistAudit.lean   # 期望：0 错误，无 sorryAx
```

CI 在每次 push 时自动执行上述两步（`.github/workflows/build.yml`）。

清单逐条索引见 [CHECKLIST.md](CHECKLIST.md)：每一条都列出对应的 Lean 声明、文件与前提，并由 `ChecklistAudit.lean` 对其中全部 202 个声明做 `#check` 与 `#print axioms`。

依赖结构（谁支撑谁、哪些分支还没接上）见 §11：底部是原文公设与转写选择，顶部是三条判据；中间按“概念树 → 模块分层 → 定理级实测链”三种颗粒度展开。

结题报告视频（4 分 01 秒，离线神经语音中文旁白）：[video/unified-field-lean-report.mp4](video/unified-field-lean-report.mp4)。

继续工作的推荐顺序：

1. **P2-13 的最后一格**（工程，约 400–700 行）：按 [G2.md](G2.md) 的路线 (e) 做定系数
   （极坐标 + 线性换元 + FTC），再实例化 δ 源。不再是基础库缺口。
2. **检验“统一”是否还有内容**：在 `SectorSource` 上加守恒约束（例如两条计数分别守恒），
   看是否产生可检验的跨扇区关系。这是目前唯一未被否证的“产生新预言”的路径。

---

## 11. 依赖地图：从公设到总判定

把当前形式化（47 个登记模块、291 定理、5576 行）整理成一张**自下而上**的依赖树：
底部是原文公设、转写选择与 Mathlib 原语，顶部是项目的总判定。

> **快照**：2026-12-02 08:50（Asia/Shanghai）。
> 范围：`defaultTargets` 里的 47 个模块（含 F2–F4 与 G2/G3 的 `GridPartition`、`FieldCover`、`FieldCompact2`、`CoulombPrep`、`GaussDelta`、`CoulombEuclid`、`GaussCoefficient`、`MaxwellSource`）。
> 数据：`analysis/deps.tsv` 由 [`analysis/ExportDeps.lean`](analysis/ExportDeps.lean) 从已编译的 olean 直接抽出——
> 419 个常量，滤掉自动生成的结构件后 **349 个节点、1385 条项目内直接依赖边**，最长链 10 层。
> 也就是说：下面每一条边都有 Lean 常量级证据，不是凭印象画的。

---

### 11.0 读法

1. **树根在顶部，树叶在底部。** 根是总判定；叶子是公设、转写选择和基础库。
2. **父子关系 = 「父依赖子」。** 所以「自下而上」= 从页面最底部出发，沿边往上，最后到根。
3. **底层是有向无环图，不是严格的树。** 多个结论共享同一底座（反平方核同时喂引力与库仑）。
   处理办法：共享底座抽成 [S1]–[S4] 只展开一次，树里用 `↗ S2` 回指。
4. **三种颗粒度，同一份数据**：概念树（§11.2–11.3）→ 模块分层（§11.4）→ 定理级实测链（§11.5）。

---

### 11.1 一眼看全

```mermaid
graph BT
  %% ---- L0 地基 ----
  BASE["地基：Vec3 代数 · Mathlib 分析/测度/散度定理"]
  SP["地基 · 球面测度 / 参考球参数化"]
  MM["地基 · MomentumModel（封面动量方程）"]
  HX["地基 · helix（§2.2.1）"]
  BX["地基 · boostX / Event（第 2 章）"]
  GM["地基 · geometricMass（§3.2）"]
  GF["地基 · gravity（§3.1–3.2）"]
  CF["地基 · coulombField（§10.1）"]
  MF["地基 · magneticField（第 8 章）"]
  NH["地基 · NuclearFieldHypothesis（第 9 章）"]
  CS["抽象 · CountedSource（标量计数）"]
  SS["抽象 · SignedSource（两条带符号计数）"]

  %% ---- L1 单扇区引理 ----
  MC["引理 · 动量约束 / 质量关系"]
  HC["引理 · 螺旋微积分"]
  LT["引理 · γ 唯一性"]
  GR["引理 · 引力径向 / 球面通量"]
  MG["引理 · 磁场三定理"]
  CQ["引理 · 库仑球面通量 q/ε"]
  GT["引理 · 场沿轨迹的导数"]
  MA["引理 · 匀速电荷偏导 = 无源麦克斯韦"]

  %% ---- L2 抽象 ----
  NK["抽象 · 反平方共同核"]
  CSK["抽象 · 源强度代数 k·count/Ω"]
  NC["抽象 · 标量耦合律 F = m·c·D"]
  SRC["抽象 · 屏蔽核力源"]
  EF["抽象 · 椭球通量 q/ε"]
  FS["抽象 · 场 C¹ / fderiv"]
  FT["抽象 · div E = 0（迹）"]
  BXF["抽象 · 盒零通量"]
  WK["抽象 · 弱形式 ∫∇φ·E = 0"]

  %% ---- L3 结论 ----
  N1["N1 标量锁死荷质比"]
  N2["N2 标量装不下中性物质"]
  N3["N3 运动数据不能定场"]
  N4["N4 第 9 章场不是核力"]
  N5["N5 屏蔽不能由公理推出"]
  N6["N6 修复的代价是零预言"]
  MRG["C 三扇区合流"]
  MV["D7 无源安培–麦克斯韦"]

  %% ---- L4 汇总 ----
  J["E 三条判据"]
  ROOT["总判定"]

  BASE --> MM
  BASE --> HX
  BASE --> BX
  BASE --> GM
  BASE --> GF
  BASE --> CF
  BASE --> MF
  BASE --> NH
  BASE --> CS
  BASE --> SS
  BASE --> SP
  BASE --> MC
  BASE --> HC
  BASE --> LT
  BASE --> GR
  BASE --> MG
  BASE --> CQ
  BASE --> MA
  BASE --> FS
  BASE --> EF
  BASE --> NK

  MM --> MC
  HX --> HC
  BX --> LT
  GM --> GR
  GF --> GR
  CF --> CQ
  MF --> MG
  SP --> NK
  NK --> GR
  NK --> CQ

  GT --> NH
  NH --> NC
  GT --> NC
  NC --> N4
  NH --> N4
  GT --> N4
  NC --> SRC
  CSK --> N5
  NK --> N5

  GM --> CSK
  CS --> CSK
  CSK --> N1
  CSK --> N2
  MM --> N3
  CF --> N3

  SS --> N6
  CSK --> MRG
  SS --> MRG
  SRC --> MRG
  NK --> MRG

  EF --> J
  FS --> FT
  FT --> BXF
  BXF --> WK
  WK --> MV

  N1 --> J
  N2 --> J
  N3 --> J
  N4 --> J
  N5 --> J
  N6 --> J
  MRG --> J
  MV --> J
  J --> ROOT
```

图中 `地基 → 引理 → 抽象 → 结论 → 汇总` 是五个概念层；同一节点可以有多个上游
（例如 `GR` 同时依赖 `GF` 和 `NK`）——这是 DAG 用边表示的常态，§11.2 的树是它的展开。

---

### 11.2 主树

```
[0] 总判定：自洽、可编译、无未证假设；公式全复现；与标准理论同构；
    「统一」只剩一套源强度代数 + 三条密度律
│
├── [A] 正面核算：原文七处公式逐条落地（P1/P2/P3）
│   ├── [A1] 动量与质量：MomentumModel → momentum_constraint → mass_relation
│   │     └─ 反例 mass_relation_counterexample：去掉正交条件后质量化简式不成立
│   ├── [A2] 螺旋：helix → helix_hasDerivAt → helix_arcLength_at_light_speed
│   │     └─ 弦长 ⟺ 光行距离：helix_chord_sq_eq_light_travel_sq_iff
│   ├── [A3] 洛伦兹：boostX → 双光锥条件 → boostX_reciprocity_iff → lorentzGamma_unique
│   │     └─ 反例 light_rays_do_not_fix_scale：「只保光速」允许任意共同缩放
│   ├── [A4] 引力：geometricMass + gravity → gravity_radial
│   │     └─ → gravity_spherical_flux → gravity_flux_from_count（通量 ∝ 总计数）
│   ├── [A5] 磁场：magneticField = c⁻² v×E → magnetic_orthogonal / magnetic_normSq
│   ├── [A6] 库仑：coulombField → coulomb_spherical_flux = q/ε
│   ├── [A7] 匀速运动电荷：movingElectricAt_spatial/time → moving_fields_maxwell_at_derivatives
│   └── [A8] 力候选：momentumTerms → electric_match_iff / magnetic_match_forces_mass_rate_zero
│         └─ 核力扇区的最小补全：nuclearForce = m·c·D（标量耦合律）
│
├── [B] 六条实质性结论（原文没有这些句子）
│   ├── [N1] 标量共同源锁死荷质比
│   │     └─ CountedSource.strength = k·count/Ω → strength_div_eq_coupling_div
│   │        → charge_mass_ratio_universal
│   ├── [N2] 标量源装不下中性物质
│   │     └─ 同一 strength 代数 → scalar_cannot_separate（「正质量 + 零电荷」无解）
│   ├── [N3] 仅凭运动数据不能预测场
│   │     └─ MomentumModel（只含 c, m, v）+ coulombField（还要 q）
│   │        → momentum_does_not_fix_electric_source → no_electric_predictor_from_momentum_data
│   ├── [N4] 第 9 章候选场不能是核力
│   │     ├─ 模型假设 NuclearFieldHypothesis：D = gravityTrajectoryRate
│   │     ├─ nuclear_hypothesis_at_rest / nuclear_hypothesis_constant_radius
│   │     ├─ 标量耦合律 → nuclearForce_tangential（← gravityRate_dot_radius）
│   │     │   → no_radial_from_scalar_coupling（切向，绝不径向）
│   │     └─ 对照 Yukawa：nuclear_tangential_differs_from_yukawa
│   ├── [N5] 屏蔽不能由公理推出
│   │     ├─ uniform_density_strength：均匀密度 ⇒ 源强度与半径无关
│   │     └─ inverse_square_flux：⇒ 球面通量与半径无关
│   └── [N6] 修复的代价是零预言
│         ├─ SignedSource：mass = kg(c₊+c₋)/Ω，charge = kq(c₊−c₋)/Ω
│         ├─ realizes_any_pair → no_ratio_constraint（同一质量可配任意电荷）
│         └─ counts_roundtrip（两参数、两个就够）
│
├── [C] 三扇区合流：源强度 = 耦合 × 角密度
│   ├── [C1] 引力   = G  × count/Ω              gravity_is_sectorStrength
│   ├── [C2] 电磁   = kq × (c₊ ∓ c₋)/Ω          mass_is_sectorStrength / charge_is_sectorStrength
│   ├── [C3] 核力   = g  × ρe^{−μr}(1+μr)       nuclear_is_sectorStrength
│   │     └─ NuclearSource：径向、吸引、静态、短程（屏蔽因子是独立边界条件，见 N5）
│   └── [C4] 共同通量核：↗ S1 球面测度 + ↗ S2 inverse_square_flux
│         └─ screenedDensity_zero：μ = 0 时三扇区在代数上完全重合
│
├── [D] 分布层（P2-13，21/21，已完成）
│   ├── [D1] 面积元 = 余因子向量        EllipsoidArea.area_scaling
│   ├── [D2] 通量桥接 → q/ε            EllipsoidFlux.moving_charge_surface_flux
│   ├── [D3] 曲面测度 + 换元            SurfaceMeasure.integral_ellipsoidSurfaceMeasure
│   ├── [D4] 无奇点：C¹ → fderiv 迹 = 0  FieldSmooth → FieldTrace → FieldCoords
│   ├── [D5] 盒零通量                   BoxFlux → FieldBox.flux_zero_of_box_away_from_charge
│   ├── [D6] 弱形式（电荷之外）          FieldWeak.weak_divergence_free_off_charge
│   ├── [D7] 无源安培–麦克斯韦           MaxwellVacuum.ampere_maxwell_off_charge
│   ├── [D8] ⬜ 包围电荷的 δ 源（断点）   缺 div(x/|x|³) = 4πδ₀ 或「带洞区域的散度定理」
│   └── [D9] 前沿：F1 ✅ → F2 ✅ → F3 ✅ → F4 ✅ → G1 ✅ → G2（进行中）→ G3
│         └─ 并列路线：H1 BoxShell → H2 面抵消 → H3 盒 ↔ 椭球（已判接不上 q/ε）
│
└── [E] 三条判据（由 A–D 汇总）
    ├── ① 自洽共同源：有，但要扇区化 + 屏蔽边界，且不减少参数    ← B, C
    ├── ② 场方程：通量层有（S2），分布层缺 δ 源（D8）             ← C, D
    └── ③ 可区分预言：没有（与标准理论同构；连 (m,q) 都无约束）  ← A, N6
```

---

### 11.3 逐枝展开

#### 11.3.0 L−1：转写选择（真正的地基）

这些不是定理，也不可能被证；它们是让上面一切成立的**约定的地基**。§1.4 已声明，
依赖图里必须把它们画出来，否则会把「编码选择」误读成「物理结论」。

| 选择 | 出现处 | 后果 |
| --- | --- | --- |
| `gravity = −(Gm)/r³ · x`，向内 | `UnifiedField.gravity` | 引力通量带负号；核力吸引性以此为参照 |
| `c = 1`，`C` 当光速矢量，`C₀` 与 `C` 分开 | `MomentumModel`、§10 归一化 | 质量关系里的 `c²` 与场归一化 `k := q s²/(4πε₀)` 都依赖它 |
| `fullAngle = 4π`，球面测度按面积归一 | `gravity_spherical_flux`、`coulomb_spherical_flux` | 通量公式里的 `4π` 是约定，不是推导 |
| 螺旋轴向取 z、固定 `R, ω, h` | `helix` | 弧长与光速条件只在这一族里成立 |
| 洛伦兹推导额外假定「线性 + 正负光线各自保持 + 反向同缩放系数」 | `longitudinal_light_rays_and_origin`、`boostX_reciprocity_iff` | `lorentzGamma_unique` 的「唯一」依赖这条额外条件；`light_rays_do_not_fix_scale` 说明缺了它会怎样 |
| 质量用「位移线计数 / 角测度」定义 | `geometricMass` | N1、N2、N5 都是这条读法的后果 |
| 第 9 章把「场沿轨迹的变化率」当作独立场 | `NuclearFieldHypothesis` | N4 的全部负面结论由此而来 |
| 屏蔽因子 `e^{−μr}` 作为独立边界条件 | `screening` | N5 的正面版：短程性必须外挂 |

#### 11.3.1 共享底座 S1–S4

**S1 · 球面测度与参考球**（`SolidAngleMeasure`、`EllipsoidArea.sphereParam`）

```
参考球参数化 sphereParam（‖u p‖² = r²）
├── sphere_cross / sphere_area_normSq（面积元）
├── gravity_sphere_integral（球面上的通量积分）
└── uniform_angular_density_average（均匀密度 = 总计数/总立体角）
```
被 C4、D2、D3 复用。

**S2 · 反平方共同核**（`CommonSourceLaw.inverse_square_flux`）

```
inverse_square_flux : ∫ κ·x/r³ · x/r dμ = fullAngle · κ      （r ≠ 0，μ 总面积 = fullAngle·r²）
├── gravity_flux_common_kernel   （κ = −Gm）
├── coulomb_flux_common_kernel   （κ = q/(fullAngle·ε)）
├── signed_source_flux           （扇区化之后两条通量定律同时成立）
└── nuclearStrength_flux         （κ 换成屏蔽后的强度）
```
**一条引理、四个扇区实例**——这就是「几何核相同」的全部内容。

**S3 · 源强度代数**（`CountedSource`）

```
strength s = s.coupling * s.count / s.solidAngle
├── geometricMass_eq_strength      （§3.2 的质量就是它）
├── strength_div_eq_coupling_div   →  N1
├── charge_mass_ratio_universal    →  N1
├── ratio_variation_needs_sector_data → N1 的逆否
└── scalar_cannot_separate         →  N2（在 SectorSource 里，名字空间是 SignedSource）
```

**S4 · 带符号计数**（`SignedSource`）

```
mass   = kg * (c₊ + c₋) / Ω
charge = kq * (c₊ − c₋) / Ω
├── ofMassCharge + mass/charge_ofMassCharge（反解）
├── realizes_any_pair / realizes_any_ratio  →  N6
├── counts_roundtrip                        →  N6（两参数恰好够）
└── no_ratio_constraint                     →  N6（也是判据③的直接证据）
```

#### 11.3.2 A · 正面核算（对应 README §3）

| 结论 | 直接依赖 | 文件 |
| --- | --- | --- |
| 动量模长约束 | `normSq_scale`、`normSq_relative` | `UnifiedField` |
| 质量化简 + 反例 | `momentum_constraint` + 正交条件 `transverse_iff` | `UnifiedField` |
| 螺旋速率/弧长/弦长 | `helix_hasDerivAt`、`helix_arcLength_at_light_speed` | `HelixCalculus` |
| 洛伦兹形式与 γ 唯一 | `longitudinal_light_rays_and_origin`、`boostX_reciprocity_iff` | `UnifiedField`、`LorentzReal` |
| 引力通量 ∝ 计数 | `gravity_radial` → `gravity_flux_from_count` | `UnifiedField` |
| 磁场正交/模长/共线为零 | `magneticField` 的三个定理 | `UnifiedField` |
| 库仑通量 = q/ε | `coulomb_spherical_flux` | `UnifiedField` |
| 四条无源麦克斯韦 | `moving_fields_maxwell_at_derivatives` | `MovingFieldCalculus`、`FieldChecks` |
| 力候选与匹配条件 | `momentumTerms`、`electric_match_iff`、`magnetic_match_forces_mass_rate_zero` | `FieldChecks` |
| 核力耦合律 | `nuclearForce`、`nuclearForce_eq_momentumCandidate` | `NuclearCoupling` |

#### 11.3.3 B · 六条结论的依赖（对应 README §4）

```
N1 标量锁死荷质比
  └─ S3.strength_div_eq_coupling_div ──► charge_mass_ratio_universal
      （前提：两扇区共用同一 count 与 Ω；耦合非零）

N2 装不下中性物质
  └─ S3.strength ──► scalar_cannot_separate
      （m ≠ 0、kq ≠ 0、Ω ≠ 0 时无解）

N3 运动数据不能定场
  ├─ MomentumModel（签名里只有 c, m, C, v）
  └─ coulombField（还要 q）──► momentum_does_not_fix_electric_source
                              └─► no_electric_predictor_from_momentum_data（需要对「共同数据」签名）

N4 第 9 章场不是核力
  ├─ NuclearFieldHypothesis ──► nuclear_hypothesis_at_rest / _constant_radius
  ├─ nuclearForce = m·c·D ──► nuclearForce_tangential（← gravityRate_dot_radius）
  │                           └─► no_radial_from_scalar_coupling
  └─ 对照模型 yukawaRadialForce ──► nuclear_tangential_differs_from_yukawa
      三条后果：定半径 ⟂ 径向；F ∝ v；场依赖试探体速度（不是静态外场）

N5 屏蔽不能由公理推出
  ├─ uniform_density_strength（均匀密度 ⇒ 强度与 r 无关）
  └─ inverse_square_flux（⇒ 通量与 r 无关）
     所以短程性只能是独立边界条件

N6 修复的代价
  └─ SignedSource ──► realizes_any_pair ──► no_ratio_constraint
                     └─ counts_roundtrip（反解唯一，两参数够）
```

#### 11.3.4 C · 三扇区合流（对应 README §5）

```
              coupling × density
引力   G   × count/Ω          ← geometricMass（S3）
电磁   kq  × (c₊ ∓ c₋)/Ω      ← SignedSource（S4）
核力   g   × ρe^{−μr}(1+μr)   ← nuclearField（独立边界条件）
                │
                └── 同一个通量核（S2）：∫ = fullAngle · (−强度)
                    μ = 0 ⇒ screenedDensity = ρ ⇒ 三扇区代数重合
```

要点：**统一在代数层成立，在参数层不成立**——没有共享参数把三扇区连起来。

#### 11.3.5 D · 分布层与前沿（对应 P2-13.md）

已完成的链（无奇点部分；最后一步 F4 把「盒子」推广到「任意避开奇点的紧支撑」）：

```
EllipsoidArea.area_scaling          面积元 = 余因子向量
  → EllipsoidFlux.moving_charge_surface_flux     ∫(E·n) = q/ε
  → SurfaceMeasure.integral_ellipsoidSurfaceMeasure  换元定理（真测度）
  → FieldSmooth.hasFDerivAt_fieldCoords         C¹ / Fréchet 导数
  → FieldTrace.fderiv_trace_fieldCoords         div E = 0（迹）
  → FieldCoords / FieldBox                      坐标搬运 + 盒零通量
  → FieldWeak.weak_divergence_free_off_charge   ∫∇φ·E = 0
  → MaxwellVacuum.ampere_maxwell_off_charge     电荷之外 curl B = ∂ₜE
```

原先的断点已闭合：

```
D8 ✅ div E = (q/ε)·δ₀     经 GaussCoefficient.grad_dot_field_integral
   （线性换元 diag(1,s,s) 归约到库仑核 + 极坐标 + 径向 FTC；绕开了带洞散度定理）
```

前沿（P2-13.md 的 F/G/H 编号，本图把它接在 D8 下面）：

```
F1 Cutoff.hat（✅）→ F2 GridPartition.gridPsi3（✅）→ F3 FieldCover / FieldCompact（✅）
   → F4 FieldCompact2.weak_divergence_free_off_charge_compact（✅）
   → G1 supp(div E) ⊆ {0}（✅）
   → G2 定系数 ∫∇φ·E = −(q/ε)φ(0)（GaussCoefficient，✅）→ G3 δ 源实例化（MaxwellSource，✅）
H1 BoxShell 六砖块（✅）→ H2 盒→盒通量不变（面抵消）→ H3 盒↔椭球（已判不可接）
```

`Cutoff → GridPartition → Bump/FieldCover → FieldCompact → FieldCompact2` 现在是一条接通到 F4 的链，
终点 `FieldCompact2` 没有下游（G2 还没写）。`BoxShell` 更靠外：它的下游本来就是空的（H3 已判不可接）。
G2 的实现正在工作区推进（`CoulombPrep.lean`、`GaussDelta.lean`，均未登记）。

#### 11.3.6 E · 三条判据

| 判据 | 结论 | 依赖 |
| --- | --- | --- |
| ① 是否有自洽的共同源？ | 有，但需扇区结构 + 屏蔽边界，且不减少自由参数 | C（合流）、N5、N6 |
| ② 是否能推出各场方程？ | 通量形式可以；分布形式缺 δ 源 | S2、D1–D8 |
| ③ 是否有可区分预言？ | 没有 | A（同构）、N6（`no_ratio_constraint`） |

判据③是要害：它把「存在」问题从哲学争论变成一个**可判定**的命题，而当前的判定是「没有」。

---

### 11.4 模块分层（从 import 依赖自动计算）

深度 = 到 `UnifiedField` / Mathlib 的最长 **import 链**（与 §11.5 的常量级深度不是同一把尺子：那里最深 10 层，这里 14 层）。同层模块互不依赖。

| 深度 | 模块 | 主题 |
| --- | --- | --- |
| 0 | `UnifiedField` | 原文定义与单点定理：Vec3、动量、螺旋、引力、电磁、洛伦兹 |
| 0 | `BoxFlux`、`Cutoff`、`PointChargeSource` | 三个独立起点：散度定理、一维光滑帽、狄拉克源 |
| 1 | `Vec3Calculus`、`SolidAngleMeasure`、`LorentzReal`、`MaxwellSourceReduction`、`FieldChecks`、`HelixSourceChecks`、`GridPartition` | 向量微积分、球面测度、γ 唯一性、模层化简、力候选、螺旋够不到轴线、三维乘积单位分解 |
| 2 | `MomentumCalculus`、`HelixCalculus`、`GravityCalculus`、`MovingFieldCalculus`、`CommonSourceLaw`、`CommonSourceChecks`、`InertialForceChecks`、`Bump` | 四条求导链 + 共同源代数 + 共同核 + 盒上的光滑 bump |
| 3 | `MovingChargeFlux`、`MovingChargeIntegrability`、`NuclearFieldChecks`、`SectorSource`、`StreamlineFamily` | 椭球面积向量、可积性、第 9 章两条推论、带符号计数、流线族 |
| 4 | `EllipsoidArea`、`NuclearComparison` | 面积元 = 余因子、Yukawa 对照 |
| 5 | `EllipsoidFlux`、`NuclearCoupling` | 椭球通量 q/ε、核力耦合律 |
| 6 | `NuclearSource`、`SurfaceMeasure` | 屏蔽核力源、曲面测度与换元 |
| 7 | `SectorMerge`、`FieldSmooth` | 三扇区合流、场的光滑性 |
| 8 | `FieldTrace` | fderiv 的迹 = 0 |
| 9 | `FieldCoords` | `Coords3 ⇄ Fin 3 → ℝ` 搬运 |
| 10 | `FieldBox` | `Fin 3` 坐标散度、远离电荷的盒零通量 |
| 11 | `FieldWeak`、`BoxShell` | 弱形式、盒壳六砖块 |
| 12 | `MaxwellVacuum` | 电荷之外的无源安培–麦克斯韦 |
| 12 | `FieldCover` | 紧集的正管状邻域与网格参数（F3） |
| 13 | `FieldCompact` | 连续性、可积性、网格单元刻画（F4 拼装） |
| 14 | `FieldCompact2` | 弱形式推广到任意紧支撑、避开电荷（F4 终点） |

注意和直觉相反的两点：

- **最深的链在分布层**（14 层），不是物理结论层。物理结论（N1、N6）反而只有 1–2 层深——它们是**代数**结论，不依赖分析机器。
- **`PointChargeSource`、`BoxFlux`、`Cutoff` 的项目内依赖边为 0**：只依赖 Mathlib，是三条独立起点。`BoxFlux` 已被 `FieldBox` 接上，`Cutoff` 已被 `GridPartition` 接上；只剩 `PointChargeSource` 仍无下游。

---

### 11.5 定理级实测链（`analysis/deps.tsv`）

| 链 | 深度 | 路径（自动抽取，省略 `ZhangUnifiedField.`） |
| --- | --- | --- |
| 分布层主链 | 10 | `Coords3 → Qsq → fieldComponent → fieldCoords → contDiffOn_fieldCoords → hasFDerivAt_fieldCoords → deriv_fderiv_y → fderiv_trace_fieldCoords → fderiv_trace_fieldFin → moduleDivergence_fieldDerivCols → ampere_maxwell_off_charge` |
| F4 主链（同深度） | 10 | `… → fderiv_trace_fieldFin → weak_divergence_free_off_charge → weak_divergence_free_off_charge_compact` |
| 共同核 | 5 | `Vec3 → dot → normSq → inverse_square_flux → nuclearField_flux → nuclearStrength_flux` |
| 核力负面链 | 5 | `Vec3 → scale → gravityTrajectoryRate → gravityRate_dot_radius → nuclearForce_tangential → no_radial_from_scalar_coupling` |
| 修复代价 | 2 | `mass_ofMassCharge → realizes_any_pair → no_ratio_constraint` |

最后一条只有两层，是整张图最值得注意的地方：**推翻「标量共同源」的论证不需要任何分析**，
只需要一条除法恒等式。按实测深度：N1、N2、N6 是 0–2 层（纯代数）；N3 是 3–4 层，N4、N5 是 5 层
（要借 `gravityTrajectoryRate` 或 `inverse_square_flux` 的分析链）。

---

### 11.6 断头与在研分支

「断头」= 项目内没有任何下游消费者。逐个确认过，它们不是遗漏：

| 节点 | 状态 | 说明 |
| --- | --- | --- |
| `BoxShell` | 无下游 | 六砖块覆盖已证；通往 δ 源的那一步被判不可接（盒链接不上椭球 q/ε） |
| `Cutoff` | 仅 `GridPartition` 一个下游 | F1 地基 |
| `GridPartition` | 下游是 `Bump`／`FieldCover` | F2 已完成并登记：三维乘积单位分解 |
| `Bump` | 被 `FieldCover` 使用 | F3 零件（已登记） |
| `FieldCompact2` | 无下游 | F4 终点；G2 的入口 |
| `CoulombPrep`、`GaussDelta`、`CoulombEuclid`、`EuclidTransport`、`GaussCoefficient`、`MaxwellSource` | 均已登记 | G2/G3 的实现，已全部完成 |
| `PointChargeSource` | 经 `MaxwellSource` 接入 δ 源层 | P2-7 的狄拉克源弱连续性 |
| `StreamlineFamily` | 无下游 | P2-6 的检查性结果（方向惰性、非均匀权重无共同密度） |
| `CommonSourceChecks` | 无下游 | N3 的结论性结果，本身即终点 |
| `ProbeShift.lean` | 未登记、未导入 | 一条 `rfl` 级搬运引理，实验残留 |

反过来，按跨模块入边数，**被依赖最多**的底座是 `UnifiedField`（523 条）、`FieldSmooth`（53）、
`SurfaceMeasure`（46）、`MovingFieldCalculus`（32）、`FieldCoords`（31）、`Cutoff`（25）——
`UnifiedField` 是公设地基，中间几个是分布层那条深链的承重墙，`Cutoff` 则是 F 前沿的地基。

---

### 11.7 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"

lake build                                   # 41 个模块
lake env lean analysis/ExportDeps.lean       # 重新生成 analysis/deps.tsv
```

`analysis/ExportDeps.lean` 遍历 `Environment`，对每个项目常量取
`ConstantInfo.getUsedConstantsAsSet`，据此写两列：直接依赖、传递依赖。
它不属于 `defaultTargets`，不参与 `lake build`。

改图的方式：改 Lean，重跑上面两行。图会跟着变；本节 §11.4–§11.5 里的数字都是这么来的。

---

## 12. 结语

这个项目的产出不是“证明或证伪张祥前的理论”，而是把它的**可判定部分**钉死了：
哪些公式复现得出来、哪些读法必然自相矛盾、哪些缺口是公理层面的、以及“统一”在形式化之后还剩下什么。

结论可以用三句话概括：

- **能算的都算对了**：原文的定量结果都能复现，且与标准理论同构。
- **不能算的地方，缺口都在同一处**：标量共同源、静态核力、短程性、分布源。
- **补上缺口要付代价**：扇区化让质量与电荷独立，但不再产生任何可检验的约束（`no_ratio_constraint`）。

形式化到此为止。剩下的问题不是 Lean 能回答的，而是物理本身要回答的。

---

## 13. 许可

本项目**代码与文档**采用 [MIT License](LICENSE)：可以自由使用、修改、分发，包括商业用途，只需保留版权声明与许可文本。引用或基于本仓库继续工作时，建议注明出处：

```
https://github.com/itongxiaojun/zhang-unified-field-lean
```

**不在 MIT 授权范围内**的是底本与转写素材：`source/` 下的《统一场论》第 7 版原文、其插图与 OCR 产物，版权归作者张祥前所有，仅用于本项目的转写与核验；作者或权利人要求即移除。`tex/` 下的排版稿同样以原作为底本。

被形式化的**理论内容**本身归其原作者；本文档与 Lean 代码只对“转写与验证”这部分工作主张 MIT。

