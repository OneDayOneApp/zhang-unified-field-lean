# A Lean 4 Formalization of Zhang Xiangqian's *Unified Field Theory*

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean-toolchain)

[中文](README.md) | **English**

Based on the [7th revised edition](https://zhangxiangqian.me/files/统一场论（中理排版新）.pdf) (in Chinese), transcribed and checked line by line in Lean 4 + Mathlib.

This file is the **single canonical document**: scope and method, current status, formula-by-formula verification, the six substantive conclusions, the three-sector merge, the item-by-item checklist, and how to reproduce everything. The per-item index (Lean declaration, file, and hypotheses for each claim) is in [CHECKLIST.md](CHECKLIST.md) (in Chinese). The bottom-up dependency map (postulates to verdict, tree-shaped) is section 11 of [README.md](README.md) (in Chinese).

Contents: 0 One-line conclusion · 1 Scope and method · 2 Status · 3 Formula-by-formula verification · 4 Six substantive conclusions · 5 Three-sector merge · 6 Item-by-item checklist · 7 One open item · 8 What this document does not claim · 9 Three criteria · 10 Reproducing and continuing · 11 License.

---

## 0. One-line conclusion

The transcription based on the 7th revised edition is **self-consistent, compiles, and has no unproven assumptions**; every quantitative formula in the source text is reproduced, but what is reproduced is **isomorphic to standard electrodynamics and Newtonian gravity**, and yields no prediction that could distinguish it from standard theory. The theory's distinctive "unification" claim survives formalization only in a weak form: **one source-strength algebra, three density laws**.

---

## 1. Scope and method

### 1.1 Source text

Zhang Xiangqian, *Unified Field Theory*, 7th revised edition (中理排版新). In-repo copy: [source/统一场论第7版.docx](source/统一场论第7版.docx) (copyright belongs to the author; used only for transcription and verification here; removed on request). Scope of the transcription: the cover momentum equation, §2.2.1 helical trajectory, Ch. 2 Lorentz transformation, §3.1–3.2 mass and gravitational field, §5.2 the four momentum-derivative terms, Ch. 8 magnetic field, Ch. 9 the "nuclear force field", Ch. 10 uniformly moving charge and the Coulomb field.

### 1.2 Toolchain

| Item | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib`, rev `0df444a360ea` (v4.33.1) |
| Build | `lake build` → `Build completed successfully (2886 jobs)`, exit code 0 |
| Language settings | `autoImplicit false` (`UnifiedField.lean`) |
| CI | GitHub Actions: `lean-action` build + `ChecklistAudit.lean` axiom audit |

### 1.3 Verification protocol

In this document, **"proved" means all four of the following hold**:

1. `lake build` passes for the whole project (47 registered modules, all in `defaultTargets`);
2. the sources contain no `sorry`, `admit`, custom `axiom`, `unsafe`, `opaque`, or `@[extern]`;
3. `#print axioms` on every key theorem reports only the three standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`;
4. names are reproducible: [ChecklistAudit.lean](ChecklistAudit.lean) runs `#check` and `#print axioms` on every identifier appearing in the README, with 0 errors.

### 1.4 One limit that must be stated

What the formalization guarantees is: **under this encoding, from these definitions, the conclusions hold.** It does *not* guarantee that the encoding is faithful to the source text. Writing `gravity` as `−Gm/r³·x`, treating `C` as a light-velocity vector, taking `fullAngle = 4π`, and setting `c = 1` are all transcription choices. Where the source is ambiguous, the formalization can only fix one reading.

---

## 2. Status

### 2.1 Totals

| Metric | Value |
| --- | --- |
| Registered modules | 47 |
| Registered lines of code | 5576 |
| Theorems | 291 |
| Definitions/structures | 125 |
| Checklist items checked | 26 |
| Checklist items open | 0 |

### 2.2 Module inventory

| Module | Theorems | Topic |
| --- | --- | --- |
| `UnifiedField` | 25 | Faithful transcription of the source formulas: momentum constraint, helix, gravity, electromagnetism, Lorentz |
| `FieldChecks` | 9 | §5.2 four candidates, solid-angle density, four source-free Maxwell equations |
| `MovingFieldCalculus` | 5 | Spatial/time derivatives of a uniformly moving charge |
| `MovingChargeIntegrability` | 4 | Inverse-square bound, local integrability, pairing with test functions |
| `GravityCalculus` | 3 | Ch. 9 derivative of the gravitational field along a trajectory |
| `HelixCalculus` | 5 | Helix arc length and light-speed condition |
| `HelixSourceChecks` | 3 | The helix misses the axis / the spherical cap |
| `MovingChargeFlux` | 3 | Ellipsoid cofactor area vector and flux |
| `PointChargeSource` | 2 | Dirac source and weak continuity |
| `MaxwellSourceReduction` | 2 | Linear-algebra reduction usable for distributions |
| `SolidAngleMeasure` | 2 | Flux integrals over spherical measure |
| `InertialForceChecks` | 2 | Signs of the inertial term and Newtonian gravity |
| `NuclearFieldChecks` | 2 | Two corollaries of the Ch. 9 "nuclear force hypothesis" |
| `NuclearComparison` | 2 | Comparison with a static Yukawa model |
| `CommonSourceChecks` | 1 | Counterexample to unique predictability |
| `LorentzReal` | 2 | Uniqueness of γ over ℝ |
| `MomentumCalculus` | 1 | Unified derivative of the four momentum terms |
| `CommonSourceLaw` | 7 | Common-source algebra and common flux kernel |
| `SectorSource` | 8 | Signed counts: m and q independent |
| `NuclearCoupling` | 8 | Scalar coupling law for the nuclear force and its consequences |
| `NuclearSource` | 7 | Four features of a screened radial source |
| `SectorMerge` | 8 | Three sectors merge into "coupling × angular density" |
| `Vec3Calculus` | 0 | Helper definitions for componentwise differentiation |
| `StreamlineFamily` | 6 | Streamline family: directions, weights, counting measure; direction inertness |
| `EllipsoidArea` | 7 | Parametric area element = cofactor vector |
| `EllipsoidFlux` | 10 | Area factor yields the flux `∫(E·n)·area = q/ε` |
| `SurfaceMeasure` | 7 | Surface measure and change-of-variables theorem |
| `BoxFlux` | 1 | Zero flux of a divergence-free field through a box |
| `FieldSmooth` | 10 | Continuity, C¹ and Fréchet derivatives of field components |

---

## 3. Formula-by-formula verification

The table records each source formula, the result proved, and its hypotheses.

| Source location | Formula or claim | Lean definitions and theorems | Hypotheses and scope |
| --- | --- | --- | --- |
| Cover momentum equation | Rest momentum m₀C₀, moving momentum m(C−v); the two have equal magnitude | `MomentumModel`, `momentum_constraint`, `mass_relation` | C₀ and C are used for the rest and moving cases respectively. The mass simplification additionally requires (C−v) ⊥ v; `mass_relation_counterexample` checks the case where that condition is missing. |
| §2.2.1 | Cylindrical helical trajectory | `helix`, `helix_hasDerivAt`, `helix_arcLength_at_light_speed`, `helix_chord_sq_eq_light_travel_sq_iff` | Fixed radius R, angular velocity ω, axial speed h. Speed c requires (Rω)²+h²=c². Arc length is interpreted for t≥0. |
| Ch. 2 Lorentz transformation | Coordinate transformation from the light-speed relation along x and relative motion | `longitudinal_light_rays_and_origin`, `boostX_reciprocity_iff`, `boostX_preserves_all_intervals_iff`, `lorentzGamma_unique` | Origins coincide and linearity is assumed; the forward and backward light rays are preserved separately. Using the same scale factor in the reverse frame is an extra condition that fixes the normalization. For |β| < 1 the positive scale factor is unique and equals 1/√(1−β²). |
| §3.1–3.2 | Mass and radial gravitational field from the displacement-line count | `geometricMass`, `gravity_geometric`, `gravity_radial`, `gravity_flux_from_count` | Radius and the solid angle used are nonzero. The spherical flux is the sphere's area times the constant normal component. |
| §5.2 | Derivatives of the four moving-momentum terms | `movingMomentum_hasDerivAt` | m, C, v are differentiable at the same instant. The physical reading of each term requires an independent field model. |
| Ch. 8 and §10.1 | Magnetic cross-product relation and Coulomb field | `magneticField`, `magnetic_orthogonal`, `magnetic_normSq`, `coulomb_spherical_flux` | The magnetic formula uses the velocity and the moving-case electric field in the same frame; the physical reading requires c>0. The electrostatic flux requires nonzero radius, permittivity and full solid angle. |
| Ch. 9 | Rate of change of the gravitational field along a trajectory at fixed mass | `euclideanRadius_hasDerivAt`, `gravityEuclidean_hasDerivAt` | The trajectory is differentiable and the point considered is away from the origin. Reading the derivative as a nuclear force field remains a physical hypothesis. |

### 3.1 Verification results

| Source location | Result |
| --- | --- |
| Cover momentum equation | The magnitude constraint holds; without the orthogonality condition the mass simplification **fails**, and Lean produces a counterexample |
| §2.2.1 helix | Speed squared, light-speed condition, arc length, and the equivalence of chord length with light travel distance |
| Ch. 2 Lorentz | Linearity + two-way light-speed conditions ⇒ the boost form; the same reverse scale factor ⇒ γ is unique and equals `1/√(1−β²)` |
| §3.1–3.2 mass and gravity | Geometric mass, radial gravity, and spherical flux proportional to the total count |
| §5.2 four momentum terms | Unified derivative formula; the four candidates are dimensionally consistent in SI |
| Ch. 8 magnetic field | Orthogonal to both v and E; norm identity; zero when collinear |
| Ch. 9 nuclear force field | Zero on a stationary trajectory; for constant-radius motion, ∝ speed |
| Ch. 10 Coulomb field | Spherical flux `q/ε`; the uniformly moving charge satisfies the four source-free Maxwell equations |

### 3.2 Kinematics and transformations

`longitudinal_light_rays_and_origin`, `boostX_preserves_all_intervals_iff`, `boostX_reciprocity_iff`, `light_rays_do_not_fix_scale` (preserving light rays alone allows an arbitrary common scale, so a reverse same-factor condition must be added), `lorentzGamma_unique`.

### 3.3 Fields and sources

Necessary and sufficient conditions for a common displacement-line density (`common_density_iff`), the averaging theorem for uniform density (`uniform_angular_density_average`), the fact that total count does not determine local density (`total_count_does_not_imply_uniform`), gravitational flux, Coulomb flux, ellipsoidal electric flux `q/ε` and zero magnetic flux, and the four source-free Maxwell equations for a uniformly moving charge (`moving_fields_maxwell_at_derivatives`).

### 3.4 Distributions and integrability

The Dirac source action and weak continuity for a moving point charge (`moving_charge_weak_continuity`); for a sub-luminal moving charge, the inverse-square bound on electric-field components, local integrability of the electric and magnetic components, and integrable pairing of the electric components with continuous compactly supported test functions; the module-level algebra showing that the reduction applies to distributions (`ampere_from_gauss_for_translation`, `magnetic_gauss_from_longitudinal_faraday`).

---

## 4. Six substantive conclusions

The first five are negative or boundary conclusions; the sixth is a cost. They matter more than the "formula accounting" because they are what the formalization **actually produces** — sentences that are not in the source text.

### N1 · A scalar common source locks the charge-to-mass ratio

**Theorems**: `strength_div_eq_coupling_div`, `charge_mass_ratio_universal`, `ratio_variation_needs_sector_data`.

If two sectors share **the same scalar count** and **the same angular measure**, the ratio of their strengths is determined by the ratio of the couplings alone, independent of both the count and the angular measure. Hence any two bodies have the same charge-to-mass ratio. In other words: a scalar count cannot simultaneously host independent mass and charge.

### N2 · A scalar source cannot host neutral matter

**Theorem**: `scalar_cannot_separate`.

In the scalar-source model, "positive mass + zero charge" has no solution (the electromagnetic coupling and angular measure being nonzero). This is exactly the situation of the neutron and of a neutral atom as a whole. The scalar reading is therefore not "unfinished" but in conflict with the most basic observed form of matter.

### N3 · Kinematic data alone cannot predict the field

**Theorems**: `momentum_does_not_fix_electric_source`, `no_electric_predictor_from_momentum_data`.

The same momentum data can be paired with two different charges, giving different Coulomb fields; no predictor that reads only the common motion and mass data can reproduce all Coulomb fields the model allows.

**Qualification**: the strength of this claim depends on the choice of the "common data" signature. The field depends on charge while the signature contains no charge, so "cannot predict" is almost automatic. What it precisely captures is **underdetermination**, not "the theory is false".

### N4 · The Ch. 9 candidate field cannot be the nuclear force

**Theorems**: `no_radial_from_scalar_coupling`, `ansatz_depends_on_velocity`, `nuclear_tangential_differs_from_yukawa`, `nuclearForce_constant_radius`.

Ch. 9 takes "the rate of change of the gravitational field along the trajectory" as the nuclear force field. The scalar coupling law for the nuclear sector is unique: read the §5.2 nuclear term `m·Ċ` as `m·c·D`, i.e. `F = m·c·D`. This yields three consequences:

- for constant-radius motion the force is **orthogonal to the radius** (purely tangential);
- the force is **proportional to velocity** (`F = m·c·(−Gm/r³)·v`);
- the field **depends on the test body's velocity**, so it is not any static external field (the same location with two velocities gives two different fields).

All three are opposite to the observed features of the nuclear force (radial, attractive, short-range, nearly static). This is not a matter of "the coefficient being off": under any scalar coupling the field is bound to behave this way.

### N5 · Screening cannot be derived from the axioms

**Theorems**: `uniform_density_strength`, `inverse_square_flux`.

§3.2 defines mass using a **uniform** angular density; a uniform density makes the source strength independent of radius, hence the spherical flux independent of radius. So "short range" cannot be derived from uniform density: it must be added to the theory as an **independent boundary condition**.

### N6 · The price of the repair is zero prediction

**Theorems**: `realizes_any_pair`, `counts_roundtrip`, `no_ratio_constraint`.

Replacing the scalar count by two signed counts (mass = sum, charge = difference) restores independence: any `(m, q)` can be realized, the counts are uniquely recovered from `(m, q)`, so exactly two parameters suffice. But the same mass can carry any charge (both 0 and 1 are realizable): the common source **imposes no constraint on `(m, q)`**.

Conclusion: the repair is feasible, but it is "one more degree of freedom in exchange for independence", and it **produces no new testable relation**.

---

## 5. Three-sector merge: the final form of "unification"

The formalization compresses the source strength of all three sectors into one expression:

```
source strength = coupling × angular density
```

| Sector | Angular density | Coupling | Flux vs radius |
| --- | --- | --- | --- |
| Gravity | `count / Ω` (uniform, §3.2) | `G` | constant |
| Electromagnetism | `(count₊ ∓ count₋) / Ω` (signed) | corresponding coupling | constant |
| Nuclear force | `ρ · e^{-μr} · (1 + μr)` (screened) | `g` | exponential decay |

**What is shared**: the same algebraic form, the same inverse-square flux kernel (`inverse_square_flux`), and the same "count / angular measure" language.

**What is not**: the density law. The nuclear screening density is an extra input; `screenedDensity_zero` shows that at `μ = 0` it reduces to the constant density, so the three sectors coincide algebraically.

**Therefore**: the theory's "unification" holds at the level of form, but its content is **bookkeeping unification**, not **parameter unification**. No shared parameter links the three sectors, so there is no cross-sector prediction.

---

## 6. Item-by-item checklist

### P1 · Momentum derivatives and forces (5/5)

- [x] Define the four signed §5.2 candidates in one reference frame. In SI, both (mass rate × velocity) and (mass × acceleration) have units of N. The magnetic field B is in T; comparisons with the candidate forces use q(v×B).
- [x] Electric-force matching condition. For nonzero charge, the candidate equals qE if and only if E=(ṁ/q)C.
- [x] Necessary condition for the magnetic-force match. For nonzero speed, equality with q(v×B) requires ṁ=0. When ṁ=0 both mass-rate terms vanish; at v=0 the magnetic candidate is zero.
- [x] Signs of the inertial term and Newtonian gravity. For nonzero mass, −ma cancels mg if and only if a=g; direct equality requires a=−g. Both use the same frame and the same test mass.
- [x] **Nuclear coupling law and its consequences.** The scalar coupling law `F = m·c·D` connects the §5.2 nuclear term to the Ch. 9 field (equivalently, the mass rate is `c·D`, with `c` carrying the m/s³ → N dimensional conversion). Hence: the force vanishes on a stationary trajectory; for constant-radius motion it is proportional to velocity and orthogonal to the radius; so scalar coupling cannot turn the Ch. 9 field into a radial force — radial attraction requires non-scalar coupling. See `NuclearCoupling.lean`. The conclusion is negative, but the coupling law itself is fixed.

### P2 · Fields and sources (12/13)

- [x] **Displacement-line density.** Two angular domains have a common density if and only if count is proportional to solid angle. For a given angular measure, an almost-everywhere constant density equals total count divided by total solid angle. Two equal-angle domains can have counts 1 and 3, so total count does not determine local density.
- [x] **Gravitational flux.** For a given spherical measure and its total area, prove the flux formula by real integration.
- [x] **Uniformly moving charge.** Set c=1, write the Ch. 10 formula in the ellipsoidal-denominator form in relative coordinates, and absorb the common constant into k. For the source's SI electric-field normalization, k corresponds to q(1−β²)/(4πε₀). Verify the spatial partials and the laboratory time derivative, and check the four source-free Maxwell equations where the denominator is positive.
- [x] **Nuclear force hypothesis.** State the Ch. 9 correspondence hypothesis explicitly, and prove that it predicts a zero field on a stationary trajectory and a field proportional to trajectory velocity for constant-radius motion.
- [x] A single helix with fixed nonzero cylindrical radius cannot reach the axis, nor any spherical cap whose transverse radius is smaller than that radius.
- [x] **Streamline family.** Make the displacement lines explicit as finitely many direction cells (direction label, solid angle, weight); cell count = weight × solid angle, and the family's counting measure is the sum of cell counts. Uniform weights yield the §3.2 mass `k·ρ`; the spherical flux of the induced field is exactly `−fullAngle·G·k·total count`, depending only on the total count. Two negative checks: the direction label enters no result (changing directions changes neither mass nor field), and with non-uniform weights the family has no common angular density. See `StreamlineFamily.lean`.
- [x] Define the Dirac source action for a moving point charge and a longitudinal current, and verify the weak form of charge continuity. The charge coefficient is q, the current coefficient qβ, and the pairing integral vanishes when the test function vanishes at the time endpoints.
- [x] On the reference-sphere area measure, use the cofactor area vector of the scaling map to verify that the moving ellipsoid's electric flux is q/ε₀ and its magnetic flux is zero, independent of the reference-sphere radius.
- [x] Verify the linear-algebra reduction that applies to distributional derivatives. For uniform translation with B=β eₓ×E, the electric Gauss law and J=βρ imply the Ampère–Maxwell equation; the longitudinal component of Faraday's law implies the magnetic Gauss law.
- [x] For a sub-luminal moving point charge, under Lebesgue measure on three-dimensional relative space, prove the inverse-square bound on electric-field components, local integrability of the electric and magnetic components, and that the electric components can be paired with continuous compactly supported test functions. See `MovingChargeIntegrability.lean`.
- [x] For constant-radius tangential motion with positive radius, the radial component of the Ch. 9 candidate field is zero, while the radial force of the chosen static attractive Yukawa model is nonzero. No scalar conversion factor removes this difference.
- [x] **Independent nuclear source and boundary condition.** Construct an exponentially screened radial source: the field is `-(coupling·e^{-μr}·(1+μr))/r³ · x`. Verify item by item: purely radial (cross product zero), attractive (radial component negative), static (depends only on position), short-range (per unit distance the source strength grows by at most a factor `2e^{-μ}`); the radial component equals the comparison model `yukawaRadialForce` pointwise, and the spherical flux uses the same geometric kernel. Cost: the screening factor `e^{-μr}` is an independent boundary condition and cannot be derived from a uniform angular density. See `NuclearSource.lean`.
- [ ] Distributional electric Gauss law and Faraday law. **The geometric core, the area-integral bridge, the surface measure and the change-of-variables theorem are complete**: the parametric area element becomes `r·sinθ` times the cofactor vector under `diag(s,1,1)` (`EllipsoidArea.lean`); the flux integral is rewritten as the standard surface integral `∫ (E·n)·area factor dμ = q/ε` (`EllipsoidFlux.lean`); `SurfaceMeasure.lean` makes the area factor a genuine measure on coordinate triples (`withDensity + map`, with measurability of the parametrization and area factor obtained from continuity), and proves the change-of-variables theorem `∫_surface g dσ = ∫_reference sphere g(Φu)·area factor dμ`, leaving only the two natural hypotheses "parametrization coordinates measurable, integrand measurable". Remaining: integration by parts after removing the singularity, the boundary limit, and instantiating the `MaxwellSourceReduction` reduction at these distributional derivatives.

### P3 · Common assumptions and their limits (8/8)

- [x] **Common kinematic model and independence of charge.** The momentum model constrains only light speed, body velocity and mass. Lean gives a counterexample where the same momentum data admit two charges whose Coulomb fields differ.
- [x] **Non-unique predictability.** With the test point and electrostatic constant fixed, Lean proves that no predictor reading only common motion and mass data can reproduce all Coulomb fields the model allows.
- [x] **Extra input for recording fields.** The gravitational field currently needs mass or angular-domain counts, the electromagnetic field needs charge and a reference frame, and the nuclear candidate needs a specified trajectory plus the Ch. 9 correspondence hypothesis.
- [x] **Algebraic form of the common source.** Write the §3.2 mass and the §10.1 charge in the same shape "source strength = coupling × count / angular measure"; the §3.2 geometric mass is an instance of that strength.
- [x] **Common geometric kernel.** One inverse-square flux lemma yields both the gravitational flux −fullAngle·G·m and the Coulomb flux q/ε; the two sectors share one proof. See `CommonSourceLaw.lean`.
- [x] **The cost of a scalar count.** If two sectors share one scalar count and one angular measure, the ratio of their strengths is determined by the ratio of the couplings alone; so one scalar count cannot host independent mass and charge. To host both, the common source must be sector-resolved — precisely the extra input that `no_electric_predictor_from_momentum_data` demands.
- [x] **Sector-resolved common source.** Split the count into two signed displacement-line families: mass is the sum of the two counts, charge the difference. Any pair `(m, q)` is realizable and any charge-to-mass ratio is realizable; the counts are uniquely recovered from `(m, q)`, so sectorization needs exactly two parameters and two suffice. A scalar source provably cannot do this (zero charge with positive mass has no solution). The two flux laws are unchanged. See `SectorSource.lean`.
- [x] **Three-sector merge.** Each sector's source strength is written as `coupling × angular density`: gravity uses the §3.2 count density, electromagnetism the signed count density, and the nuclear force the screened density `ρ·e^{-μr}·(1+μr)`. One algebra, three density laws; the screened density reduces to the uniform density at `μ=0`, so "gravity and electromagnetism have radius-independent flux" and "the nuclear force is short-range" differ only by this one density law. The spherical flux still comes from the same geometric kernel (with κ replaced by the screened value). See `SectorMerge.lean`.

---

## 7. One open item

### P2-13 · Distributional electric Gauss law and Faraday law

The gap has four steps (details in the "P2-13 four-step breakdown" of [CHECKLIST.md](CHECKLIST.md), in Chinese):

- **(a) Change of variables**: from the reference-sphere area measure to the ellipsoid's true surface measure, with Jacobian = cofactor. **Complete**: `EllipsoidArea` (area element = cofactor vector), `EllipsoidFlux` (bridge to `∫(E·n)·area factor dμ = q/ε`), `SurfaceMeasure` (genuine measure and change-of-variables theorem).
- **(b) Integration by parts**: Mathlib's divergence theorem holds only on axis-aligned boxes; `BoxFlux.flux_zero_of_divergence_free` already gives "zero net flux of a divergence-free field through a box"; the C¹ and `HasFDerivAt` assembly for the field components is complete in `FieldSmooth`, leaving "divergence zero + box instantiation".
- **(c) Shell-cutting or ε-neighborhood limit**: cancellation of internal faces when boxes are glued.
- **(d) Boundary limit → δ source**, and instantiation of `MaxwellSourceReduction`.

This is the project's only real measure-theory engineering task. P2-6 (streamline family) is complete via `StreamlineFamily` and is no longer open.

---

## 8. What this document does not claim

- **It does not claim the theory is true.** Formalization does not touch physical reality; every conclusion is "holds under this encoding".
- **It does not claim the theory is false.** N1–N6 rule out certain **readings** (a scalar common source, the Ch. 9 field as the nuclear force), not the whole book.
- **It does not claim the transcription is error-free.** Definitions are choices; where the source is ambiguous, only one reading can be fixed.
- **It does not claim to be peer review.** This is a reproducible record of a single formalization project.

---

## 9. Three criteria for whether the theory "exists"

The formalization splits the vague question into three decidable sub-questions:

| Criterion | Status |
| --- | --- |
| 1. Is there a self-consistent common source? | **Yes**, but it needs sector structure and a screening boundary condition (N5), and it does not reduce the number of free parameters (N6) |
| 2. Can the field equations be derived? | **Partly**: the flux form can (one geometric kernel); the distributional form is incomplete (P2-13) |
| 3. Is there a prediction distinguishable from standard theory? | **No**. The proved content is isomorphic to standard electrodynamics and gravity; `no_ratio_constraint` shows not even `(m, q)` are constrained |

Criterion 3 is what matters for "exists" as a physical theory. To change it one must add content beyond the current axioms — and any such content immediately invites the question "on what grounds?", which is exactly what formalization cannot supply.

---

## 10. Reproducing and continuing

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                          # expected: Build completed successfully
lake env lean ChecklistAudit.lean   # expected: 0 errors, no sorryAx
```

CI runs both steps on every push (`.github/workflows/build.yml`).

The per-item index is in [CHECKLIST.md](CHECKLIST.md) (in Chinese): each item lists its Lean declaration, file and hypotheses, and `ChecklistAudit.lean` runs `#check` and `#print axioms` on all 130 declarations.

Report video (3:03, Chinese narration): [video/unified-field-lean-report.mp4](video/unified-field-lean-report.mp4).

Recommended order for further work:

1. **P2-13** (large): the change of variables is done; integration by parts, the boundary limit and the distributional instantiation remain.
2. To test whether "unification" still has content: add conservation constraints on `SectorSource` (e.g. the two counts are separately conserved) and see whether a testable cross-sector relation appears. This is currently the only unfalsified path to a new prediction.

---

## 11. License

The **code and documentation** of this project are released under the [MIT License](LICENSE): use, modify and redistribute freely, including commercially, provided the copyright notice and the license text are retained. If you cite this work or build on it, please link to the repository:

```
https://github.com/itongxiaojun/zhang-unified-field-lean
```

**Not covered by MIT**: the source material. The 7th-edition text of *Unified Field Theory* under `source/`, together with its figures and OCR output, is copyright the author, Zhang Xiangqian, and is used here only for transcription and verification; it will be removed on the author's or rights holder's request. The typeset edition under `tex/` is likewise derived from the original.

The formalized theory itself belongs to its original author; the MIT grant here covers only the transcription and verification work — the Lean code and these documents.
