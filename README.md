# 张祥前《统一场论》的 Lean 4 形式化

[**中文**](README.md) | [English](README.en.md)

以[第 7 版整理修订本](https://zhangxiangqian.me/files/统一场论（中理排版新）.pdf)为底本，用 Lean 4 + Mathlib 逐条转写并验证。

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

目录：0 一句话结论 · 1 范围与方法 · 2 现状 · 3 原文公式核算 · 4 六条实质性结论 · 5 三扇区合流 · 6 逐条清单 · 7 已完成的 P2-13 · 8 本文档不主张什么 · 9 三条判据 · 10 复现与继续 · 11 结语。

P2-13 的完整分解与完成度见 [P2-13.md](P2-13.md)。整张依赖地图（自下而上、树形，从公设到总判定）见 [DEPENDENCY.md](DEPENDENCY.md)。

---

## 0. 一句话结论

以第 7 版整理修订本为底本的转写**自洽、可编译、无未证假设**；原文的定量公式在形式化中都能被复现，但复现出来的内容**与标准电动力学、牛顿引力同构**，没有产生任何与标准理论可区分的新预言。理论特有的“统一”主张，在形式化之后只剩一个很弱的形式：**一套源强度代数，三条密度律**。

分布形式的电高斯定律与法拉第定律也已证毕：`div E = (q/ε)δ₀`（`GaussCoefficient.grad_dot_field_integral`），并以分布为模实例化了 δ 源安培–麦克斯韦（`MaxwellSource.ampere_maxwell_delta_source`）。清单 26/26 全部关闭。

---

## 1. 范围与方法

### 1.1 底本

张祥前《统一场论》第 7 版整理修订本（中理排版新）。转写范围：封面动量方程、§2.2.1 螺旋轨迹、第 2 章洛伦兹变换、§3.1–3.2 质量与引力场、§5.2 动量导数四项、第 8 章磁场、第 9 章“核力场”、第 10 章匀速运动电荷与库仑场。

### 1.2 工具链

| 项目 | 值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib`，rev `0df444a360ea`（v4.33.1） |
| 构建 | `lake build` → `Build completed successfully (2769 jobs)`，退出码 0 |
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

依赖结构（谁支撑谁、哪些分支还没接上）见 [DEPENDENCY.md](DEPENDENCY.md)：底部是原文公设与转写选择，顶部是三条判据；中间按“概念树 → 模块分层 → 定理级实测链”三种颗粒度展开。

结题报告视频（4 分 01 秒，离线神经语音中文旁白）：[video/unified-field-lean-report.mp4](video/unified-field-lean-report.mp4)。

继续工作的推荐顺序：

1. **P2-13 的最后一格**（工程，约 400–700 行）：按 [G2.md](G2.md) 的路线 (e) 做定系数
   （极坐标 + 线性换元 + FTC），再实例化 δ 源。不再是基础库缺口。
2. **检验“统一”是否还有内容**：在 `SectorSource` 上加守恒约束（例如两条计数分别守恒），
   看是否产生可检验的跨扇区关系。这是目前唯一未被否证的“产生新预言”的路径。

---

## 11. 结语

这个项目的产出不是“证明或证伪张祥前的理论”，而是把它的**可判定部分**钉死了：
哪些公式复现得出来、哪些读法必然自相矛盾、哪些缺口是公理层面的、以及“统一”在形式化之后还剩下什么。

结论可以用三句话概括：

- **能算的都算对了**：原文的定量结果都能复现，且与标准理论同构。
- **不能算的地方，缺口都在同一处**：标量共同源、静态核力、短程性、分布源。
- **补上缺口要付代价**：扇区化让质量与电荷独立，但不再产生任何可检验的约束（`no_ratio_constraint`）。

形式化到此为止。剩下的问题不是 Lean 能回答的，而是物理本身要回答的。
