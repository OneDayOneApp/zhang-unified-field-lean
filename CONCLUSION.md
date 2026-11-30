# 《统一场论》Lean 形式化：结题报告

本文档汇总 `zhang-unified-field-lean` 当前的形式化状态、已证结论、结论的边界，以及剩余工作。
它不替代 [README.md](README.md)（后者是逐条勾选的清单），而是给出一份可引用的整体判断。

---

## 0. 一句话结论

以第 7 版整理修订本为底本的转写**自洽、可编译、无未证假设**；原文的定量公式在形式化中都能被复现，
但复现出来的内容**与标准电动力学、牛顿引力同构**，没有产生任何与标准理论可区分的新预言。
理论特有的“统一”主张，在形式化之后只剩一个很弱的形式：**一套源强度代数，三条密度律**。

---

## 1. 范围与方法

### 1.1 底本

张祥前《统一场论》第 7 版整理修订本（中理排版新）。转写范围：封面动量方程、§2.2.1 螺旋轨迹、
第 2 章洛伦兹变换、§3.1–3.2 质量与引力场、§5.2 动量导数四项、第 8 章磁场、第 9 章“核力场”、
第 10 章匀速运动电荷与库仑场。

### 1.2 工具链

| 项目 | 值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib`，rev `0df444a360ea`（v4.33.1） |
| 构建 | `lake build` → `Build completed successfully (2769 jobs)`，退出码 0 |
| 语言设置 | `autoImplicit false`（`UnifiedField.lean`） |

### 1.3 验证口径

本文档中“已证”指同时满足以下四条：

1. `lake build` 全项目通过（23 个登记模块，全部在 `defaultTargets` 内）；
2. 源码中不存在 `sorry`、`admit`、自定义 `axiom`、`unsafe`、`opaque`、`@[extern]`；
3. 对每条关键定理执行 `#print axioms`，足迹只有 `propext`、`Classical.choice`、`Quot.sound`
   三条 Lean 标准公理；
4. 名称可复现：[ChecklistAudit.lean](ChecklistAudit.lean) 对 README 中出现的全部标识符
   执行 `#check` 与 `#print axioms`，0 错误。

### 1.4 一个必须声明的上限

形式化保证的是：**在这套编码下，从这些定义出发，结论成立**。它不保证编码忠实于原文。
把 `gravity` 写成 `−Gm/r³·x`、把 `C` 当作光速矢量、取 `fullAngle = 4π`、约定 `c = 1` 等，
都是转写选择。原文若有歧义，形式化只能固定其中一种读法。

---

## 2. 现状

### 2.1 总量

| 指标 | 数值 |
| --- | --- |
| 已登记模块 | 29 |
| 已登记代码行 | 2679 |
| 定理 | 152 |
| 定义/结构 | 80 |
| 清单已勾选 | 25 |
| 清单未决 | 1 |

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

---

## 3. 已建立的结果

### 3.1 原文公式的核算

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

`longitudinal_light_rays_and_origin`、`boostX_preserves_all_intervals_iff`、
`boostX_reciprocity_iff`、`light_rays_do_not_fix_scale`（说明“仅保光速”允许任意共同缩放，
必须外加反向同系数条件）、`lorentzGamma_unique`。

### 3.3 场与源

位移线密度的充要条件（`common_density_iff`）、均匀密度的平均值定理
（`uniform_angular_density_average`）、总计数不足以定局部密度
（`total_count_does_not_imply_uniform`）、引力通量、库仑通量、椭球电通量 `q/ε` 与磁通零、
匀速运动电荷的四条无源麦克斯韦方程（`moving_fields_maxwell_at_derivatives`）。

### 3.4 分布与可积性

移动点电荷的狄拉克源作用与弱连续性（`moving_charge_weak_continuity`）；
亚光速移动电荷电场分量的逆平方界、电场与磁场各分量的局部可积性、
以及电场分量与连续紧支撑测试函数的可积配对；
“化简适用于分布”的模层面代数（`ampere_from_gauss_for_translation`、
`magnetic_gauss_from_longitudinal_faraday`）。

---

## 4. 六条实质性结论

前五条是负面或边界结论，第六条是代价。它们比“公式核算”更重要，因为它们是
形式化**真正产生**的东西——原文里没有这些句子。

### N1 · 标量共同源锁死电荷质量比

**定理**：`strength_div_eq_coupling_div`、`charge_mass_ratio_universal`、`ratio_variation_needs_sector_data`。

若两个扇区共用**同一个标量计数**与**同一个角测度**，则两扇区的强度之比只由耦合之比决定，
与计数、角测度都无关。于是任意两个物体的电荷质量比相同。
即：标量计数无法同时容纳独立的质量与电荷。

### N2 · 标量源装不下中性物质

**定理**：`scalar_cannot_separate`。

在标量源模型中，“正质量 + 零电荷”无解（需电磁耦合与角测度非零）。
这正是中子、原子整体所处的情形。所以标量读法不是“还没做完”，而是与最基本的观测形态冲突。

### N3 · 仅凭运动数据不能预测场

**定理**：`momentum_does_not_fix_electric_source`、`no_electric_predictor_from_momentum_data`。

同一组动量数据可以配两种电荷，给出不同的库仑场；任何只读取共同运动与质量数据的预测函数，
都无法复现模型允许的全部库仑场。

**限定**：这条的力度取决于“共同数据”签名的选取。场依赖电荷而签名里没有电荷，
所以“预测不出”几乎是必然的。它精确刻画的是**欠定性**，不是“理论为假”。

### N4 · 第 9 章候选场不能是核力

**定理**：`no_radial_from_scalar_coupling`、`ansatz_depends_on_velocity`、
`nuclear_tangential_differs_from_yukawa`、`nuclearForce_constant_radius`。

第 9 章把“引力场沿轨迹的变化率”当作核力场。核力扇区的标量耦合律是唯一的：
把 §5.2 的核力项 `m·Ċ` 读成 `m·c·D`，即 `F = m·c·D`。由此得到三重后果：

- 定半径运动中力与**径向正交**（纯切向）；
- 力与**速度成正比**（`F = m·c·(−Gm/r³)·v`）；
- 该场**依赖试探体速度**，因此不是任何静态外场（同一位置、两个速度给出不同场）。

三条都与核力的观测特征（径向、吸引、短程、近静态）相反。这不是“系数没配好”，
而是该场在任何标量耦合下都注定如此。

### N5 · 屏蔽不能由公理推出

**定理**：`uniform_density_strength`、`inverse_square_flux`。

§3.2 用**均匀**角密度定义质量，均匀密度使源强度与半径无关，从而球面通量与半径无关。
所以“短程”不可能从均匀密度推出：它必须作为一条**独立的边界条件**加进理论。

### N6 · 修复的代价是零预言

**定理**：`realizes_any_pair`、`counts_roundtrip`、`no_ratio_constraint`。

把标量计数换成两条带符号计数（质量取和、电荷取差）后，质量与电荷恢复独立：
任意 `(m, q)` 都可实现，由 `(m, q)` 反解计数唯一，所以恰好两个参数、两个就够。
但同一质量可以配任意电荷（0 与 1 都给得出来）：这个共同源**对 `(m, q)` 不施加任何约束**。

结论：修复是可行的，但它是“多给一个自由度换回独立性”，
**没有产生任何可检验的新关系**。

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

**共同的部分**：同一代数形式、同一条反平方通量核（`inverse_square_flux`）、
同一套“计数/角测度”语言。

**不同的部分**：密度律。其中核力的屏蔽密度是额外输入；`screenedDensity_zero` 证明
`μ = 0` 时它退回常密度，于是三扇区在代数上完全重合。

**因此**：这个理论的“统一”在形式化层面成立，但它的内容是**记账统一**，不是**参数统一**。
没有任何一个共享参数把三扇区连起来，所以也没有跨扇区的预言。

---

## 6. 未决两项

### P2-6 · 流线族的方向、权重与计数测度

README 原文：为流线族指定方向、权重和计数测度，再检查其是否导出均匀角密度与引力公式。

缺口：需要把“位移线”（单条螺旋轨迹）显式组织成一个测度空间上的族，
并证明该族诱导的角密度确实是均匀的。`SolidAngleMeasure` 已经提供了测度层面的工具
（`uniform_angular_density_average`、`gravity_sphere_integral`），缺的是族本身的构造。

### P2-11 · 分布形式的换元与分部积分

README 原文：证明椭球余因子积分与实际表面测度的换元关系，完成挖去奇点后的分部积分及边界极限；
以此验证分布形式的电高斯定律和法拉第定律，并将线性化简实例化到这些分布导数。

已有：参考球测度下的余因子面积向量与通量（`moving_charge_ellipsoid_flux`）、
模层面的分布化简（`MaxwellSourceReduction`）、场分量的局部可积性。

缺三块：(a) 从参考球面积测度到椭球真实表面测度的换元（雅可比 = 余因子）；
(b) 挖去奇点后的分部积分；(c) 边界极限。这是本项目唯一真正的测度论工程。

**进展**：`EllipsoidArea.lean` 已完成 (a) 的几何核心——参考球的两个切向量叉积为
`r·sinθ` 倍位置矢量，经 `diag(s,1,1)` 后变为 `r·sinθ` 倍余因子向量，
因此面积缩放恰为 `‖余因子向量‖²/r²`，与工程中的 `chargeEllipsoidAreaVector` 逐点一致。
`EllipsoidFlux.lean` 进一步把通量积分改写成标准面积分 `∫ (E·n)·面积因子 dμ` 并证明其等于 `q/ε`，
即“余因子面积向量”确实承担了面积因子的角色。
`SurfaceMeasure.lean` 把面积因子做成坐标三元组 `ℝ×ℝ×ℝ` 上的真测度（`withDensity + map`），
并证明换元定理 `∫_曲面 g dσ = ∫_参考球 g(Φu)·面积因子 dμ`。
参数映射与面积因子都是连续函数，其可测性由连续性自动得到，因此换元定理只剩
"参数化坐标可测、被积函数可测"两条自然假设——(a) 到此完全闭合。
(b) 分部积分与 (c) 边界极限仍是未动的大头。

**(b) 的探针结论**：Mathlib 的散度定理
（`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`）只在**轴对齐盒子**上成立。
由它立刻得到 `BoxFlux.lean` 里的 `flux_zero_of_divergence_free`：
无散场通过盒子边界的净通量为零。要用它得到分布形式的高斯定律，还缺三步：

1. 把电场包装成 `HasFDerivAt` + `ContinuousOn`（在挖去奇点的盒子上）。
   **进展**：`FieldSmooth.lean` 已完成解析核心——把电场写成坐标三元组的分量
   `k·qᵢ/(Q·√Q)`，并证明每个分量在 `{0 < Q}` 上连续且 C¹
   （`continuousOn_fieldComponent`、`contDiffOn_fieldComponent`），
   且坐标形式与原来的 `movingElectricAt` 逐分量一致（`fieldComponent_vec3Coords`）。
   组装也已完成：`fieldCoords` 是三分量的向量值场，`contDiffOn_fieldCoords` /
   `continuousOn_fieldCoords` 给出 C¹ 与连续性，`hasFDerivAt_fieldCoords` 给出
   `HasFDerivAt (fieldCoords β k) (fderiv ℝ (fieldCoords β k) q) q`。
   待做：把 `fderiv` 的迹与 `movingElectricSpatial` 的偏导数组对上（从而散度为零），
   再实例化 `flux_zero_of_divergence_free`。这一步的入口已经打通：`fieldCoords_shift`
   证明坐标形式的场沿直线 `q + s·d` 的取值恰是原电场沿 `shiftedPoint` 的取值（逐分量 `rfl`），
   于是 `movingElectricAt_directional` 的显式方向导数可以直接搬过来；
   剩下的是用 `HasDerivAt.prodMk` 组装直线导数并与 `fderiv` 复合；
2. 把"包围电荷的两个曲面之间的壳"切成盒子并做内部面抵消，或改用 ε-邻域极限；
3. 取边界极限，得到 δ 源。

---

## 7. 本文档不主张什么

- **不主张理论为真**。形式化不触及物理实在；全部结论都是“在此编码下成立”。
- **不主张理论为假**。N1–N6 打掉的是若干**读法**（标量共同源、第 9 章场作为核力），
  不是整本书。
- **不主张转写无误**。定义是选择；原文歧义处只能固定一种读法。
- **不主张这是同行评议**。这是单次形式化工程的可复现记录。

---

## 8. 如何复现与继续

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                          # 期望：Build completed successfully
lake env lean ChecklistAudit.lean   # 期望：0 错误，无 sorryAx
```

清单逐条索引见 [CHECKLIST.md](CHECKLIST.md)：每一条都列出对应的 Lean 声明、文件与前提，
并由 `ChecklistAudit.lean` 对其中全部 130 个声明做 `#check` 与 `#print axioms`。

继续工作的推荐顺序：

1. **P2-6**（小）：构造流线族测度，复用 `SolidAngleMeasure` 的工具。
2. **P2-11**（大）：换元 + 分部积分 + 边界极限。
3. 若要检验“统一”是否还有内容：在 `SectorSource` 上加守恒约束（例如两条计数分别守恒），
   看是否产生可检验的跨扇区关系。这是目前唯一未被否证的“产生新预言”的路径。

---

## 9. 判定“理论是否存在”的三条判据

形式化把这个模糊问题拆成了三个可判定的子问题：

| 判据 | 现状 |
| --- | --- |
| 1. 是否有自洽的共同源？ | **有**，但需要扇区结构与屏蔽边界条件（N5），且不减少自由参数（N6） |
| 2. 是否能推出各场方程？ | **部分**：通量形式可以（同一几何核）；分布形式未完成（P2-11） |
| 3. 是否有与标准理论可区分的预言？ | **没有**。已证内容与标准电动力学、引力同构；`no_ratio_constraint` 说明连 `(m, q)` 之间都没有约束 |

第 3 条是“存在”作为物理理论的关键。要改变它，只能在现有公理之外增加新内容——
而任何新内容都会立刻被追问“凭什么”，这正是形式化无法代替的部分。
