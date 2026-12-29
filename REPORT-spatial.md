# Full-space localization and spatial regularity

## Results

For every $M>1$ and every centred profile with $1<m\le M$, [the solution](Shock/Solution.lean) proves the three approved statements in `HardSphereShock`.

- `exponential_localization` gives both end estimates in the $\langle v\rangle^8$ weighted supremum norm. One pair $C,\delta>0$ works for all these Mach numbers, profiles and both half-lines.
- `classical_solution` gives $C^\infty$ dependence on $x$ and $v_3\partial_x F=Q(F,F)$ at every velocity. Differentiating the interval balance law with the left endpoint fixed covers $v_3=0$.
- `derivative_decay` gives the same positive multiple of $m-1$ in the exponent for all $n\ge1$. We use half the localization rate. The proof first establishes smoothness and decay in the full weighted Banach space (`SpatialRegularity.spatial_regularity`).

## Changes from the supplied project

| Files | Change |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Phase 1 appended the three approved targets. The entire approved file stayed byte-for-byte unchanged in Phase 2. |
| [EndControl](Shock/Localization/EndControl.lean), [Entrance](Shock/Localization/Entrance.lean), [Window](Shock/Localization/Window.lean), [Residual](Shock/Localization/Residual.lean), [Localization](Shock/Localization.lean) | Ported Proposition 9.2 from the supplied `boltzmann-shocks-lean-9-2`. The weak inverse and exhaustive uniqueness control the sonic regime. Compactness controls the remaining Mach interval. The logistic weight allows absorption at either end. |
| [Inverse](Shock/Spatial/Inverse.lean), [Orbit](Shock/Spatial/Orbit.lean), [Spatial](Shock/Spatial.lean) | Ported the weighted translation argument from `ShockSpatial.lean`, including $HB+KA=I$, the inverse function theorem on the transport graph, recovery of derivatives and bounded point evaluation. |
| [Solution](Shock/Solution.lean) | Transferred the results to plain profiles using `IsProfile.to_internal` and proved the classical equation. |
| [Phase1](audit/Phase1.lean), [Verify](audit/Verify.lean), [Compare](audit/Compare.lean), [Paths](audit/Paths.lean), [coverage](audit/coverage.py) | Checked the smoothness exponent, updated declaration and header coverage, audited axiom dependencies and traced the new proof paths. |
| [README](README.md), [statement dictionary](STATEMENT.md), this report, [verification outputs](audit/spatial/), `SHA256SUMS` | Updated the guide, checking instructions, evidence and checksums. |

The old conversions between two axially symmetric spaces disappear because `Shock.Y` and `Shock.Fredholm.Velocity` are definitionally the same full weighted $C_0$ space. The correction uses all five conserved fluxes. Injectivity of the transport multiplier follows from continuity across the grazing plane. No step requires a symmetry assumption.

## Scope

The approved statements were proved without weakening. I skipped optional Phase 3. The split argument gives a bounded left inverse for each supersonic profile. A family estimate would also need control at the sonic limit, followed by bounds uniform in the profile for every successive derivative of the nonlinear translation equation. The present proof takes the norm of a single profile’s weighted translation derivative, so the prefactor can depend on $M,m,F,n$.

## Verification

The pinned Lean 4.34.1 toolchain and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` were used. The approved `Challenge.lean` has SHA-256 `9399fa745c2aa688b309678839493b6544b42597c8a366f2e7cf4784f0aef238`.

The unmodified [verify.sh](verify.sh) passed, including both negative tests and the single-threaded fresh kernel replay of `Shock`. The [statement audit](audit/spatial/phase1.txt) accepts placeholders only in the 19 challenge theorem bodies. It checks the type of `classical_solution` and the distinction between smoothness and analyticity. The [proof-path check](audit/spatial/paths.txt) found all 47 requested paths. The [full log](audit/spatial/verify.txt) includes the expected warnings for the standalone challenge and the deliberately injected negative test.

## Verbatim output

<details>
<summary>Solution axiom audit including all type checks</summary>

`lake env lean audit/Verify.lean` · [Plain text](audit/spatial/axioms.txt)

```text
Shock.hasDeriv_collision : ∀ (g h : Shock.Y),
  HasDerivAt (fun t => (Shock.collisionForm (g + t • h)) (g + t • h))
    ((Shock.linearSource g) h - (Shock.binaryLoss h) g) 0
@Shock.Damping.solve : ∀ {r : ℝ → HardSpheres.V → ℝ} {c L : ℝ}, Shock.Damping r c L → ∃ T, Shock.Solves r T
@Shock.Fredholm.compact_minimum : ∀ {K : Set Shock.Fredholm.Velocity},
  IsCompact K →
    ∀ {g : Shock.Fredholm.Velocity},
      g ∈ K →
        ∀ {v : HardSpheres.V},
          (Shock.Fredholm.coord v) g < 0 →
            ∃ f ∈ K,
              ∃ w,
                (Shock.Fredholm.coord w) f < 0 ∧
                  ∀ u ∈ K, ∀ (z : HardSpheres.V), (Shock.Fredholm.coord w) f ≤ (Shock.Fredholm.coord z) u
Shock.Fredholm.lossField_apply : ∀ (f g : Shock.Fredholm.Velocity) (v : HardSpheres.V),
  Shock.Fredholm.source ((Shock.Fredholm.lossField f) g) v =
    HardSpheres.frequency8 (Shock.Fredholm.physical f) v * Shock.Fredholm.physical g v
Shock.Fredholm.invariant_polynomial : ∀ (g : HardSpheres.V → ℝ),
  Continuous g → Shock.Fredholm.Invariant g → ∃ p, ∀ (v : HardSpheres.V), g v = Shock.Fredholm.polynomial p v
Shock.Fredholm.Gas.lift_apply : ∀ (m : Shock.Fredholm.Gas) (p : Shock.Fredholm.Moments),
  Shock.Fredholm.moments (m.liftMoments p) = p
Shock.Fredholm.flux_apply : ∀ (h : Shock.Fredholm.Velocity),
  Shock.Fredholm.flux h =
    (∫ (v : HardSpheres.V), 1 * (HardSpheres.axial v * Shock.Fredholm.physical h v),
      ∫ (v : HardSpheres.V), HardSpheres.axial v * (HardSpheres.axial v * Shock.Fredholm.physical h v),
      ∫ (v : HardSpheres.V), ‖v‖ ^ 2 * (HardSpheres.axial v * Shock.Fredholm.physical h v),
      ∫ (v : HardSpheres.V), v.ofLp 0 * (HardSpheres.axial v * Shock.Fredholm.physical h v),
      ∫ (v : HardSpheres.V), v.ofLp 1 * (HardSpheres.axial v * Shock.Fredholm.physical h v))
Shock.Fredholm.Gas.kernel_dimension : ∀ (m : Shock.Fredholm.Gas), Module.finrank ℝ ↥(↑(Shock.Fredholm.L m.M)).ker = 5
Shock.Fredholm.Gas.corrected_liouville : ∀ (m : Shock.Fredholm.Gas) (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ (h : Shock.Fredholm.BVelocity),
      Shock.Fredholm.Entire Shock.Fredholm.transport (Shock.Fredholm.coefficient b m.M) h ↔
        ∃ p, Shock.Fredholm.flux (m.tangent p) = 0 ∧ ∀ (x : ℝ), h x = m.tangent p
Shock.Fredholm.Gas.advected_modes : ∀ (m : Shock.Fredholm.Gas) (z a b : ℝ),
  Shock.Fredholm.flux (m.mode (-5 * m.T * z, 0, z, a, b)) =
    m.u • Shock.Fredholm.momentsY (m.mode (-5 * m.T * z, 0, z, a, b))
Shock.Fredholm.full_line_fredholm : ∀ (m : ℝ) (hm : 1 < m) (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ (F : Shock.Fredholm.BVelocity),
      Shock.Fredholm.Admissible F (Shock.Fredholm.upstream m).M (Shock.Fredholm.downstream m ⋯).M →
        (Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)).IsFredholm
Shock.Fredholm.physical_index : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∀ (m : ℝ) (hm : 1 < m) (F : Shock.Fredholm.BVelocity),
      Shock.Fredholm.Admissible F (Shock.Fredholm.upstream m).M (Shock.Fredholm.downstream m ⋯).M →
        (Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)).IsFredholm ∧
          (↑(Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F))).index = 1 ∧
            (Shock.Fredholm.boundedOperator (Shock.Fredholm.shockField b F)).IsFredholm ∧
              (↑(Shock.Fredholm.boundedOperator (Shock.Fredholm.shockField b F))).index = 1 ∧
                ((Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)).prod Shock.Fredholm.phaseOnGraph).IsFredholm ∧
                  (↑((Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)).prod Shock.Fredholm.phaseOnGraph)).index =
                      0 ∧
                    ((Shock.Fredholm.boundedOperator (Shock.Fredholm.shockField b F)).prod
                          Shock.Fredholm.phase).IsFredholm ∧
                      (↑((Shock.Fredholm.boundedOperator (Shock.Fredholm.shockField b F)).prod
                              Shock.Fredholm.phase)).index =
                        0
Shock.Fredholm.Phi_index : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ {z : Shock.Fredholm.State},
      1 < z.1 → Shock.Fredholm.physicalZero z → Shock.Fredholm.Continuation.IndexOne (Shock.Fredholm.Phi b) z
Shock.Fredholm.signed_start : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∃ A,
      0 < A ∧
        ∀ᶠ (m : ℝ) in Shock.Fredholm.weakMach,
          ∃ h,
            ‖Shock.Fredholm.position h‖ ≤ A * (m - 1) ^ 2 ∧
              Shock.Fredholm.signedShock m (Shock.Fredholm.weakReference b m + (Shock.Fredholm.position h).toBCF) ∧
                Shock.Fredholm.graphRegular b (Shock.Fredholm.weakReference b m + (Shock.Fredholm.position h).toBCF) ∧
                  Shock.Fredholm.boundedRegular b (Shock.Fredholm.weakReference b m + (Shock.Fredholm.position h).toBCF)
Shock.Fredholm.reference_index : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∀ᶠ (m : ℝ) in Shock.Fredholm.weakMach,
      0 < Shock.Fredholm.slowRate b m ∧
        (↑(Shock.Fredholm.referenceLine b m)).index = 1 ∧
          ((Shock.Fredholm.boundedOperator (Shock.Fredholm.shockField b (Shock.Fredholm.weakReference b m))).prod
              Shock.Fredholm.phase).IsInvertible
Shock.Fredholm.shifted_inverse : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) → (Shock.Fredholm.shiftedLine b).IsInvertible
Shock.Fredholm.transverse_inverse : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∀ (g : Shock.Fredholm.KineticPath),
      Shock.Fredholm.TransverseSource b g → ∃! h, Shock.Fredholm.TransversePath b h ∧ (Shock.Fredholm.sonicLine b) h = g
Shock.Fredholm.fixed_neighborhood_unique : ∃ r > 0,
  ∀ (m : ℝ) (F G : Shock.Fredholm.BVelocity),
    Shock.Fredholm.signedShock m F →
      Shock.Fredholm.signedShock m G →
        ‖F - Shock.Fredholm.fixed Shock.Fredholm.sonic.M‖ ≤ r →
          ‖G - Shock.Fredholm.fixed Shock.Fredholm.sonic.M‖ ≤ r → F = G
Shock.Fredholm.exhaustive_weak : Shock.Fredholm.SonicLimit →
  ∀ (b : Shock.Fredholm.Lifting),
    (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
      ∀ᶠ (m : ℝ) in Shock.Fredholm.weakMach,
        ∃ F,
          Shock.Fredholm.shock m F ∧
            Shock.Fredholm.graphRegular b F ∧
              Shock.Fredholm.boundedRegular b F ∧ ∀ (G : Shock.Fredholm.BVelocity), Shock.Fredholm.shock m G → G = F
Shock.Fredholm.Phi_zero : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ {z : Shock.Fredholm.State},
      1 < z.1 → (Shock.Fredholm.Phi b z = 0 ↔ Shock.Fredholm.signedShock z.1 (Shock.Fredholm.reconstruct z))
Shock.columns_exist : ∃ B, ∀ (j : Fin 5), ContDiff ℝ ∞ (Shock.phys (B.col j)) ∧ HasCompactSupport (Shock.phys (B.col j))
@Shock.DetailedBalance.log_form : ∀ {g : Shock.Y},
  Shock.DetailedBalance (Shock.phys g) →
    (∀ (v : HardSpheres.V), 0 < Shock.phys g v) →
      ∃ a b, ∃ c < 0, ∀ (v : HardSpheres.V), Real.log (Shock.phys g v) = a + inner ℝ b v + c * ‖v‖ ^ 2
@Shock.Fluxes.equilibrium : ∀ {g : Shock.Y} {m : ℝ},
  Shock.Fluxes m g →
    (∀ (v : HardSpheres.V), 0 ≤ Shock.phys g v) →
      Shock.DetailedBalance (Shock.phys g) → g = Shock.left m ∨ g = Shock.right m
Shock.Taper.pair_bound : ∀ (v w : HardSpheres.V),
  2 * Shock.birth Shock.taper v w + ‖v - w‖ ^ 4 / 2048 ≤
    ‖v - w‖ * (Shock.taper v + Shock.taper w) +
      Shock.Taper.errorCoeff * (HardSpheres.axial v ^ 2 * ‖w‖ ^ 2 + HardSpheres.axial w ^ 2 * ‖v‖ ^ 2)
@Shock.Profile.taper_derivative : ∀ {m : ℝ} {F : Shock.Path},
  Shock.Profile m F →
    ∀ (x : ℝ),
      ∃ d,
        HasDerivAt (fun y => Shock.flux Shock.taper (F y)) d x ∧
          d + Shock.relFourth (F x) / 4096 ≤ Shock.Taper.errorCoeff * (Shock.pressure m * Shock.moment 2 (F x))
@Shock.Profile.first_of_bulk_three : ∀ {F : Shock.Path} {R m : ℝ},
  Shock.Profile m F →
    (∀ (x : ℝ), Shock.density (F x) ≤ R) → ∀ (x : ℝ), Shock.moment 1 (F x) ≤ Shock.bulk 3 (F x) + R + 192 * R ^ 2
@Shock.Profile.recover_fourth : ∀ {F : Shock.Path} {m B R C : ℝ},
  Shock.Profile m F →
    (∀ (x : ℝ), Shock.density (F x) ≤ R) →
      (∀ (x : ℝ), Shock.moment 1 (F x) ≤ B) →
        (∀ (x : ℝ), Shock.bulk 3 (F x) ≤ C) → ∀ (x : ℝ), Shock.moment 4 (F x) ≤ 1024 * C + 2 * (4 * B) ^ 4 * R
Shock.short_intervals : ∀ (B : ℝ),
  1 ≤ B →
    ∀ {ε : ℝ},
      0 < ε →
        ∃ C,
          0 < C ∧
            ∀ {m : ℝ} {F : Shock.Path},
              Shock.Profile m F →
                Shock.SlabBudget m B → ∀ {a b : ℝ}, a ≤ b → ∫ (x : ℝ) in a..b, Shock.density (F x) ≤ ε + (b - a) * C
@Shock.uniform_normal_flux : ∀ {B : ℝ},
  1 ≤ B →
    ∃ A,
      0 < A ∧ ∀ {m : ℝ} {F : Shock.Path}, Shock.Profile m F → Shock.SlabBudget m B → ∀ (x : ℝ), Shock.bulk 0 (F x) ≤ A
@Shock.uniform_density : ∀ {B : ℝ},
  1 ≤ B →
    ∃ R,
      0 < R ∧ ∀ {m : ℝ} {F : Shock.Path}, Shock.Profile m F → Shock.SlabBudget m B → ∀ (x : ℝ), Shock.density (F x) ≤ R
Shock.no_cold_concentration : ∀ (M : ℝ), Shock.NoColdConcentration M
Shock.uniform_moments : ∀ (M : ℝ), Shock.UniformMoments M
Shock.frequency_bounds : ∀ (M : ℝ), Shock.FrequencyBounds M
Shock.isCompact_phased_profiles : ∀ (M : ℝ), IsCompact (Shock.phasedProfiles M)
Shock.sonic_limit : ∀ (M : ℝ), Shock.SonicLimit M
Shock.Assembly.slab_compact : Shock.Fredholm.SlabCompact
Shock.Assembly.sonic_limit_full : Shock.Fredholm.SonicLimit
@HardSphereShock.profile_iff : ∀ {m : ℝ} {F : ℝ → HardSphereShock.V → ℝ},
  HardSphereShock.IsProfile m F ↔
    ∃ d, Shock.Profile m (Shock.reconstruct m d) ∧ HardSphereShock.physicalPath (Shock.reconstruct m d) = F
HardSphereShock.profile_estimates : ∀ (M : ℝ),
  ∃ c C,
    0 < c ∧
      0 < C ∧
        ∀ m ∈ Set.Icc 1 M,
          ∀ (F : ℝ → HardSphereShock.V → ℝ),
            HardSphereShock.IsProfile m F →
              ∀ (x : ℝ),
                HardSphereShock.density (F x) ∈ Set.Icc (5 / 8) C ∧
                  ∫ (v : HardSphereShock.V), ‖v‖ * F x v ≤ C ∧
                    ∫ (v : HardSphereShock.V), ‖v‖ ^ 4 * F x v ≤ C ∧
                      ∀ (v : HardSphereShock.V),
                        HardSphereShock.frequency (F x) v ∈
                          Set.Icc (c * √(HardSphereShock.E v)) (C * √(HardSphereShock.E v))
@HardSphereShock.compression_gt_one : ∀ {m : ℝ}, 1 < m → 1 < HardSphereShock.compression m
HardSphereShock.sonic_profile : HardSphereShock.IsProfile 1 fun x => HardSphereShock.upstreamState 1
Shock.Fredholm.global_existence : Shock.Fredholm.DeviationCompact →
  Shock.Fredholm.SonicLimit →
    ∀ {n : ℝ}, 1 < n → ∃ F, Shock.Fredholm.shock n F ∧ ∀ (x : ℝ), Shock.Fredholm.StrictlyPositive (F x)
@Shock.strong_shock : ∀ {m : ℝ},
  1 < m →
    ∃ F,
      Shock.Profile m F ∧
        Shock.Phase m F ∧ (∀ (x : ℝ) (v : HardSpheres.V), 0 < Shock.phys (F x) v) ∧ ∀ (x : ℝ), Shock.Fluxes m (F x)
Shock.weak_profile_uniqueness : ∃ b,
  1 < b ∧
    ∀ m ∈ Set.Ioo 1 b,
      ∃ F,
        Shock.Profile m F ∧
          Shock.Phase m F ∧
            (∀ (G : Shock.Path), Shock.Profile m G → Shock.Phase m G → G = F) ∧
              ∀ (G : Shock.Path), Shock.Profile m G → ∃! s, Shock.translate G s = F
HardSphereShock.IsProfile.isometry : ∀ (R : HardSphereShock.V ≃ₗᵢ[ℝ] HardSphereShock.V) {m : ℝ}
  {F : ℝ → HardSphereShock.V → ℝ},
  HardSphereShock.IsProfile m F →
    R (HardSphereShock.axis 1) = HardSphereShock.axis 1 → HardSphereShock.IsProfile m fun x v => F x (R v)
@HardSphereShock.existence : ∀ {m : ℝ},
  1 < m →
    ∃ F,
      HardSphereShock.IsProfile m F ∧
        HardSphereShock.Phase m F ∧
          (∀ (x : ℝ) (v : HardSphereShock.V), 0 < F x v) ∧ ∀ (x : ℝ), HardSphereShock.Fluxes m (F x)
HardSphereShock.weak_uniqueness : ∃ b,
  1 < b ∧
    ∀ m ∈ Set.Ioo 1 b,
      ∃ F,
        HardSphereShock.IsProfile m F ∧
          HardSphereShock.Phase m F ∧
            HardSphereShock.AxisInvariant F ∧
              (∀ (G : ℝ → HardSphereShock.V → ℝ), HardSphereShock.IsProfile m G → HardSphereShock.Phase m G → G = F) ∧
                ∀ (G : ℝ → HardSphereShock.V → ℝ), HardSphereShock.IsProfile m G → ∃! s, (fun x v => G (x + s) v) = F
Shock.Fredholm.Localization.endControl : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ (M : ℝ),
      1 < M →
        ∃ C > 0,
          ∀ m ∈ Set.Ioc 1 M,
            ∀ f ∈ {(Shock.Fredholm.upstream m).M, (Shock.Fredholm.rightGas m).M},
              ∀ (z : Shock.Fredholm.KineticDomain),
                ‖Shock.Fredholm.position z‖ ≤ C / (m - 1) * ‖(Shock.Fredholm.Localization.endLine b f) z‖
@Shock.Fredholm.Localization.uniformEntry : ∀ {η M : ℝ},
  0 < η → 1 < M → ∃ A > 0, ∃ D > 0, ∀ m ∈ Set.Ioc 1 M, Shock.Fredholm.Localization.Entry η A D m
@Shock.Fredholm.Localization.windowGraph : ∀ {Y : Type u_1} [inst : NormedAddCommGroup Y] [inst_1 : NormedSpace ℝ Y]
  {k s : ℝ} {l r : Y} (a : Y →L[ℝ] Y),
  0 < k →
    ∀ (X : ℝ) (F G : BoundedContinuousFunction ℝ Y),
      Filter.Tendsto (⇑F) Filter.atBot (nhds l) →
        Filter.Tendsto (⇑F) Filter.atTop (nhds r) →
          s = -1 ∧ l = 0 ∨ s = 1 ∧ r = 0 →
            Filter.Tendsto (⇑G) Filter.atBot (nhds 0) →
              Filter.Tendsto (⇑G) Filter.atTop (nhds 0) →
                (∀ (x : ℝ), HasDerivAt (fun t => a (F t)) (G x) x) →
                  ∃ h,
                    (∀ (x : ℝ), ((Shock.Fredholm.val a) h) x = Shock.Fredholm.Localization.window k s X x • F x) ∧
                      ∀ (x : ℝ),
                        ((Shock.Fredholm.grad a) h) x =
                          Shock.Fredholm.Localization.window k s X x • G x +
                            Shock.Fredholm.Localization.driftWeight k s X x • a (((Shock.Fredholm.val a) h) x)
Shock.Fredholm.Localization.shockResidual : ∀ (b : Shock.Fredholm.Lifting) {m s k : ℝ},
  1 < m →
    ∀ {F : Shock.Fredholm.BVelocity},
      Shock.Fredholm.shock m F →
        ∀ {f : Shock.Fredholm.Velocity},
          Shock.Fredholm.Localization.Facing m s f →
            0 < k →
              ∀ (X : ℝ),
                ∃ z,
                  (∀ (x : ℝ),
                      ‖(Shock.Fredholm.position z) x‖ = Shock.Fredholm.Localization.window k s X x * ‖F x - f‖) ∧
                    ∀ (x : ℝ),
                      ‖((Shock.Fredholm.Localization.endLine b f) z) x‖ ≤
                        (Shock.Fredholm.Localization.quadCost * ‖F x - f‖ + k) * ‖(Shock.Fredholm.position z) x‖
@Shock.exponential_localization : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ δ > 0,
        ∀ m ∈ Set.Ioc 1 M,
          ∀ (F : Shock.Path),
            Shock.Profile m F →
              Shock.Phase m F →
                ∀ (x : ℝ),
                  (x ≤ 0 → ‖F x - Shock.left m‖ ≤ C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) ∧
                    (0 ≤ x → ‖F x - Shock.right m‖ ≤ C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|)))
@SpatialRegularity.split : ∀ {X : Type u_1} {Y : Type u_2} {Z : Type u_3} [inst : NormedAddCommGroup X]
  [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] [inst_4 : NormedAddCommGroup Z]
  [inst_5 : NormedSpace ℝ Z] (B : X →L[ℝ] Y) (A : X →L[ℝ] Z),
  B.IsFredholm → Function.Injective ⇑A → ∃ H K, ∀ (v : X), H (B v) + K (A v) = v
@SpatialRegularity.smooth_shift : ∀ {X : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] [CompleteSpace X]
  (B A : X →L[ℝ] Y) (D : Y →L[ℝ] Y),
  B.IsFredholm →
    Function.Injective ⇑A →
      ∀ (Q : X →L[ℝ] X →L[ℝ] Y) (P : X → Y),
        ContDiff ℝ ∞ P →
          ∀ (u : ℝ → X),
            Continuous u →
              u 0 = 0 →
                (∀ (t : ℝ), B (u t) = (Q (u t)) (u t) + D (A (u t))) →
                  (∀ (t : ℝ), HasDerivAt (⇑A ∘ u) (P (u t)) t) → ContDiffAt ℝ ∞ u 0
@SpatialRegularity.spatial_regularity : ∀ {M : ℝ},
  1 < M →
    ∃ δ > 0,
      ∀ m ∈ Set.Ioc 1 M,
        ∀ (F : Shock.Path), Shock.Profile m F → Shock.Phase m F → SpatialRegularity.SmoothDecay (δ * (m - 1)) ⇑F
@HardSphereShock.exponential_localization : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ δ > 0,
        ∀ m ∈ Set.Ioc 1 M,
          ∀ (F : ℝ → HardSphereShock.V → ℝ),
            HardSphereShock.IsProfile m F →
              HardSphereShock.Phase m F →
                ∀ (x : ℝ) (v : HardSphereShock.V),
                  (x ≤ 0 →
                      HardSphereShock.W v * |F x v - HardSphereShock.upstreamState m v| ≤
                        C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) ∧
                    (0 ≤ x →
                      HardSphereShock.W v * |F x v - HardSphereShock.downstreamState m v| ≤
                        C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|)))
@HardSphereShock.classical_solution : ∀ {M : ℝ},
  1 < M →
    ∀ m ∈ Set.Ioc 1 M,
      ∀ (F : ℝ → HardSphereShock.V → ℝ),
        HardSphereShock.IsProfile m F →
          HardSphereShock.Phase m F →
            (∀ (v : HardSphereShock.V), ContDiff ℝ ∞ fun x => F x v) ∧
              ∀ (x : ℝ) (v : HardSphereShock.V),
                HardSphereShock.axial v * deriv (fun y => F y v) x = HardSphereShock.Q (F x) v
@HardSphereShock.derivative_decay : ∀ {M : ℝ},
  1 < M →
    ∃ δ > 0,
      ∀ m ∈ Set.Ioc 1 M,
        ∀ (F : ℝ → HardSphereShock.V → ℝ),
          HardSphereShock.IsProfile m F →
            HardSphereShock.Phase m F →
              ∀ (n : ℕ),
                1 ≤ n →
                  ∃ C > 0,
                    ∀ (x : ℝ) (v : HardSphereShock.V),
                      HardSphereShock.W v * |iteratedDeriv n (fun y => F y v) x| ≤ C * Real.exp (-(δ * (m - 1) * |x|))
'HardSphereShock.existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.weak_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.exponential_localization' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.classical_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.derivative_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
Shock has 4560 declarations in 284 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
HardSpheres has 390 declarations in 30 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
OAI has 3675 declarations in 96 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
```

</details>

<details>
<summary>Compiled comparator</summary>

`lake env lean --run audit/Compare.lean` · [Plain text](audit/spatial/comparison.txt)

```text
Identical theorem type HardSphereShock.weak_uniqueness
Identical theorem type HardSphereShock.source_regular
Identical theorem type HardSphereShock.maxwellian_equilibrium
Identical theorem type HardSphereShock.observables_integrable
Identical theorem type HardSphereShock.gain_normalization
Identical theorem type HardSphereShock.derivative_decay
Identical theorem type HardSphereShock.collision_integrable
Identical theorem type HardSphereShock.grazing
Identical theorem type HardSphereShock.existence
Identical theorem type HardSphereShock.rate_integrable
Identical theorem type HardSphereShock.compression_gt_one
Identical theorem type HardSphereShock.classical_solution
Identical theorem type HardSphereShock.end_state_fluxes
Identical theorem type HardSphereShock.rate_normalization
Identical theorem type HardSphereShock.maxwellian_weighted
Identical theorem type HardSphereShock.sonic_profile
Identical theorem type HardSphereShock.weighted_bound
Identical theorem type HardSphereShock.exponential_localization
Identical theorem type HardSphereShock.end_parameters_pos
Matched 66 elaborated declarations, 31 definition bodies and all 19 targets.
```

</details>

<details>
<summary>Statement audit</summary>

`lake env lean audit/Phase1.lean` · [Plain text](audit/spatial/phase1.txt)

```text
@existence : ∀ {m : ℝ},
  1 < m → ∃ F, IsProfile m F ∧ Phase m F ∧ (∀ (x : ℝ) (v : V), 0 < F x v) ∧ ∀ (x : ℝ), Fluxes m (F x)
weak_uniqueness : ∃ b,
  1 < b ∧
    ∀ m ∈ Set.Ioo 1 b,
      ∃ F,
        IsProfile m F ∧
          Phase m F ∧
            AxisInvariant F ∧
              (∀ (G : ℝ → V → ℝ), IsProfile m G → Phase m G → G = F) ∧
                ∀ (G : ℝ → V → ℝ), IsProfile m G → ∃! s, (fun x v => G (x + s) v) = F
@compression_gt_one : ∀ {m : ℝ}, 1 < m → 1 < compression m
sonic_profile : IsProfile 1 fun x => upstreamState 1
@exponential_localization : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ δ > 0,
        ∀ m ∈ Set.Ioc 1 M,
          ∀ (F : ℝ → V → ℝ),
            IsProfile m F →
              Phase m F →
                ∀ (x : ℝ) (v : V),
                  (x ≤ 0 → W v * |F x v - upstreamState m v| ≤ C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) ∧
                    (0 ≤ x → W v * |F x v - downstreamState m v| ≤ C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|)))
@classical_solution : ∀ {M : ℝ},
  1 < M →
    ∀ m ∈ Set.Ioc 1 M,
      ∀ (F : ℝ → V → ℝ),
        IsProfile m F →
          Phase m F →
            (∀ (v : V), ContDiff ℝ ∞ fun x => F x v) ∧ ∀ (x : ℝ) (v : V), axial v * deriv (fun y => F y v) x = Q (F x) v
@derivative_decay : ∀ {M : ℝ},
  1 < M →
    ∃ δ > 0,
      ∀ m ∈ Set.Ioc 1 M,
        ∀ (F : ℝ → V → ℝ),
          IsProfile m F →
            Phase m F →
              ∀ (n : ℕ),
                1 ≤ n →
                  ∃ C > 0,
                    ∀ (x : ℝ) (v : V), W v * |iteratedDeriv n (fun y => F y v) x| ≤ C * Real.exp (-(δ * (m - 1) * |x|))
'HardSphereShock.IsProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 66 declarations in Challenge, including generated declarations.
Axioms apart from the listed theorem placeholders [Quot.sound, Classical.choice, propext]
Only these 19 theorem bodies use sorryAx
  HardSphereShock.existence
  HardSphereShock.weak_uniqueness
  HardSphereShock.rate_integrable
  HardSphereShock.rate_normalization
  HardSphereShock.weighted_bound
  HardSphereShock.collision_integrable
  HardSphereShock.observables_integrable
  HardSphereShock.source_regular
  HardSphereShock.grazing
  HardSphereShock.end_parameters_pos
  HardSphereShock.maxwellian_weighted
  HardSphereShock.maxwellian_equilibrium
  HardSphereShock.end_state_fluxes
  HardSphereShock.gain_normalization
  HardSphereShock.compression_gt_one
  HardSphereShock.sonic_profile
  HardSphereShock.exponential_localization
  HardSphereShock.classical_solution
  HardSphereShock.derivative_decay
Phase 1 audit passed. No local axioms or placeholders in definitions or types.
```

</details>
