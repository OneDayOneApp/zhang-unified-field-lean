# 依赖地图：从公设到总判定

把当前形式化（41 个登记模块、212 定理）整理成一张**自下而上**的依赖树：
底部是原文公设、转写选择与 Mathlib 原语，顶部是项目的总判定。

> **快照**：2026-12-02 08:50（Asia/Shanghai）。
> 范围：`defaultTargets` 里的 41 个模块（含 F2–F4 的 `GridPartition`、`Bump`、`FieldCover`、`FieldCompact`、`FieldCompact2`）。
> 数据：`analysis/deps.tsv` 由 [`analysis/ExportDeps.lean`](analysis/ExportDeps.lean) 从已编译的 olean 直接抽出——
> 419 个常量，滤掉自动生成的结构件后 **349 个节点、1385 条项目内直接依赖边**，最长链 10 层。
> 也就是说：下面每一条边都有 Lean 常量级证据，不是凭印象画的。

---

## 0. 读法

1. **树根在顶部，树叶在底部。** 根是总判定；叶子是公设、转写选择和基础库。
2. **父子关系 = 「父依赖子」。** 所以「自下而上」= 从页面最底部出发，沿边往上，最后到根。
3. **底层是有向无环图，不是严格的树。** 多个结论共享同一底座（反平方核同时喂引力与库仑）。
   处理办法：共享底座抽成 [S1]–[S4] 只展开一次，树里用 `↗ S2` 回指。
4. **三种颗粒度，同一份数据**：概念树（§2–3）→ 模块分层（§4）→ 定理级实测链（§5）。

---

## 1. 一眼看全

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
（例如 `GR` 同时依赖 `GF` 和 `NK`）——这是 DAG 用边表示的常态，§2 的树是它的展开。

---

## 2. 主树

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

## 3. 逐枝展开

### 3.0 L−1：转写选择（真正的地基）

这些不是定理，也不可能被证；它们是让上面一切成立的**约定的地基**。README §1.4 已声明，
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

### 3.1 共享底座 S1–S4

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

### 3.2 A · 正面核算（对应 README §3）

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

### 3.3 B · 六条结论的依赖（对应 README §4）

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

### 3.4 C · 三扇区合流（对应 README §5）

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

### 3.5 D · 分布层与前沿（对应 P2-13.md）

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

### 3.6 E · 三条判据

| 判据 | 结论 | 依赖 |
| --- | --- | --- |
| ① 是否有自洽的共同源？ | 有，但需扇区结构 + 屏蔽边界，且不减少自由参数 | C（合流）、N5、N6 |
| ② 是否能推出各场方程？ | 通量形式可以；分布形式缺 δ 源 | S2、D1–D8 |
| ③ 是否有可区分预言？ | 没有 | A（同构）、N6（`no_ratio_constraint`） |

判据③是要害：它把「存在」问题从哲学争论变成一个**可判定**的命题，而当前的判定是「没有」。

---

## 4. 模块分层（从 import 依赖自动计算）

深度 = 到 `UnifiedField` / Mathlib 的最长 **import 链**（与 §5 的常量级深度不是同一把尺子：那里最深 10 层，这里 14 层）。同层模块互不依赖。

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

## 5. 定理级实测链（`analysis/deps.tsv`）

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

## 6. 断头与在研分支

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

## 7. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"

lake build                                   # 41 个模块
lake env lean analysis/ExportDeps.lean       # 重新生成 analysis/deps.tsv
```

`analysis/ExportDeps.lean` 遍历 `Environment`，对每个项目常量取
`ConstantInfo.getUsedConstantsAsSet`，据此写两列：直接依赖、传递依赖。
它不属于 `defaultTargets`，不参与 `lake build`。

改图的方式：改 Lean，重跑上面两行。图会跟着变；本文件的 §4–§5 里的数字都是这么来的。
