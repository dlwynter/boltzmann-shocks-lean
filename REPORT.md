# Full-space spatial analyticity and uniform Gevrey decay

## Results

Both approved theorems are proved in [Shock/Solution.lean](Shock/Solution.lean) for the full centred class. No velocity symmetry is assumed. The complete [Challenge.lean](Challenge.lean) is byte-for-byte identical to the approved Phase A file. Its SHA-256 is `8ed1ca1d9d3ccf23351f3361ad667bce7c5d99160e66b544b2b79d65608b7e5d`.

**`analytic_profile`** holds for every $m>1$. The proof obtains a real analytic curve in the full weighted Banach space, then evaluates it at each velocity. It uses a split left inverse at the given profile. The [analytic-only comparison](audit/gevrey/analytic-only-comparison.txt), [axiom audit](audit/gevrey/analytic-only-axioms.txt), [proof paths](audit/gevrey/analytic-only-paths.txt) and [fresh kernel replay](audit/gevrey/analytic-only-replay.txt) passed before the uniform proof was integrated. The final dependency check explicitly rules out paths to the translated phase estimate, uniform recovery, the uniform slab bound and `gevrey_decay`.

**`gevrey_decay`** holds with one choice of $C,A,\delta>0$ for each $M>1$, uniformly for $1<m\le M$, every centred profile, every $n\ge1$ and all $x,v$. Writing $\varepsilon=m-1$, the conclusion is

$$
W(v)\lvert\partial_x^n F(x,v)\rvert\le
C n! (A\varepsilon)^n\varepsilon\,e^{-\delta\varepsilon |x|}.
$$

## Proof order and estimates

The standalone [translated phase estimate (7)](audit/gevrey/translated-phase.txt) and some uniform estimates had already compiled when the priority changed. They were set aside while the independent per-profile argument was proved and checked. Estimate (7) was then rechecked before the uniform proof was completed. The centring translation is zero. Both the weak start and the arbitrary competitor satisfy the phase condition, so exhaustive uniqueness identifies them as functions. The resulting difference from the reference is at most $C_0\varepsilon^2$ everywhere on the stretched line. Only the graph test is translated. The phase coefficient stays bounded and the source costs $1/\varepsilon$.

The proof stores the normalized derivatives in the original transport graph at $y=\varepsilon x$. It uses bounded logistic windows to obtain the weighted end estimates. A Catalan majorant solves the factorial induction directly. The [proof guide](README.md#analyticity-of-a-fixed-profile) explains the estimates and both recovery arguments.

## Changes

| Files | Purpose |
| --- | --- |
| [Derivatives](Shock/Gevrey/Derivatives.lean), [Quadratic](Shock/Gevrey/Quadratic.lean), [Pair](Shock/Gevrey/Pair.lean) | Normalized graph elements, differentiated equation, bilinear bound on increments and the fixed-profile split estimate |
| [Weighted](Shock/Gevrey/Weighted.lean), [Majorant](Shock/Gevrey/Majorant.lean), [Bounds](Shock/Gevrey/Bounds.lean) | Two end estimates, Catalan recurrence and factorial bounds in the velocity norm |
| [Taylor](Shock/Gevrey/Taylor.lean), [Analytic](Shock/Gevrey/Analytic.lean) | Banach-valued Taylor convergence and spatial analyticity |
| [Phase](Shock/Gevrey/Phase.lean), [Slab](Shock/Gevrey/Slab.lean), [Unweighted](Shock/Gevrey/Unweighted.lean), [Uniform](Shock/Gevrey/Uniform.lean) | The weak inverse, openness on the compact slab, scalar mean value theorem and uniform constants |
| [Solution](Shock/Solution.lean) | Transfer of both conclusions to plain physical profiles |
| [Phase1](audit/Phase1.lean), [Verify](audit/Verify.lean), [Compare](audit/Compare.lean), [Paths](audit/Paths.lean), [coverage](audit/coverage.py) | Statement and solution audits, comparison of the 21 theorem types and source headers, proof dependencies and separation of the two proofs |
| [README](README.md), [STATEMENT](STATEMENT.md), [earlier report](REPORT-spatial.md), this report, [logs](audit/gevrey/), `SHA256SUMS` | Proof guide, approved dictionary entries, verification records and source checksums |

## Verification

Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` were used. The [approved challenge elaboration](audit/gevrey/challenge-elaboration.txt) produced only the expected warnings for its 21 explicit theorem placeholders. The solution imports no challenge declarations. All solution constants, including generated declarations, use only `propext`, `Classical.choice` and `Quot.sound`.

The unchanged [verify.sh](verify.sh) passed. The [full log](audit/gevrey/verify.txt) includes the [statement audit](audit/gevrey/phase1.txt), [86 proof paths and four excluded dependencies](audit/gevrey/paths.txt), both negative tests and a single-threaded fresh kernel replay. The two negative tests deliberately insert an axiom and a placeholder into isolated temporary copies. A separate [clean build](audit/gevrey/clean-build.txt) started without local build artifacts and reused the pinned external packages. Its comparator, solution axiom audit and proof-path outputs were byte-for-byte identical to those of the final run.

## Verbatim final outputs

<details>
<summary>Solution axiom audit and type checks</summary>

`lake env lean audit/Verify.lean` · [Plain text](audit/gevrey/axioms.txt)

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
@Shock.Fredholm.Gevrey.normalized_graph : ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X]
  (T : X →L[ℝ] X) {ε k : ℝ},
  0 < ε →
    0 < k →
      ∀ {F : ℝ → X},
        SpatialRegularity.SmoothDecay k F →
          ∀ {n : ℕ}, 0 < n → ∃ z, ∀ (x : ℝ), ((Shock.Fredholm.val T) z) x = Shock.Fredholm.Gevrey.u ε F n x
Shock.Fredholm.Gevrey.differentiated : ∀ (b : Shock.Fredholm.Lifting) {ε m : ℝ},
  0 < ε →
    ∀ {F : Shock.Fredholm.BVelocity},
      Shock.Fredholm.shock m F →
        ContDiff ℝ ∞ ⇑F →
          ∀ {n : ℕ},
            0 < n →
              ∀ {z : Shock.Fredholm.KineticDomain},
                (∀ (x : ℝ), (Shock.Fredholm.position z) x = Shock.Fredholm.Gevrey.u ε (⇑F) n x) →
                  ∀ (x : ℝ),
                    ((Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)) z) x =
                      ε • Shock.Fredholm.Gevrey.remQ ε (⇑F) n x
@Shock.Fredholm.Gevrey.quadratic : ∀ {ε w : ℝ},
  0 < ε →
    0 ≤ w →
      w ≤ 1 →
        ∀ {F : ℝ → Shock.Fredholm.Velocity},
          ContDiff ℝ ∞ F →
            ∀ {n : ℕ} {x : ℝ} {D : ℕ → ℝ},
              (∀ (j : ℕ), 0 < j → j < n → ‖Shock.Fredholm.Gevrey.u ε F j x‖ ≤ D j * w) →
                ‖Shock.Fredholm.Gevrey.remQ ε F n x‖ ≤
                  ‖Shock.Fredholm.Gevrey.q‖ * Shock.Fredholm.Gevrey.quadraticSum D n * w
Shock.Fredholm.Gevrey.weighted_end : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ {M : ℝ},
      1 < M →
        ∃ δ > 0,
          ∃ H > 0,
            ∀ m ∈ Set.Ioc 1 M,
              ∀ (F : Shock.Fredholm.BVelocity),
                Shock.Fredholm.shock m F →
                  ∀ (z : Shock.Fredholm.KineticDomain) (U : ℝ),
                    0 ≤ U →
                      (∀ (x : ℝ),
                          ‖((Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)) z) x‖ ≤
                            (m - 1) * U * Real.exp (-(δ * (m - 1) * |x|))) →
                        ∀ (X : ℝ),
                          ‖(Shock.Fredholm.position z) X‖ ≤
                            H * (‖Shock.Fredholm.position z‖ + U) * Real.exp (-(δ * (m - 1) * |X|))
@Shock.Fredholm.Gevrey.factorial_majorant : ∀ {d T Q : ℝ},
  0 < d →
    0 < T →
      ∃ C > 0,
        ∃ A > 0,
          ∃ D,
            D 0 = d ∧
              (∀ (n : ℕ), 0 ≤ D n) ∧
                (∀ (n : ℕ), T * (D n + Q * Shock.Fredholm.Gevrey.quadraticSum D (n + 1)) ≤ D (n + 1)) ∧
                  ∀ (n : ℕ), 0 < n → D n ≤ C * A ^ n
Shock.Fredholm.Gevrey.fixed_recovery : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ {m : ℝ},
      1 < m →
        ∀ {F : Shock.Fredholm.BVelocity},
          Shock.Fredholm.shock m F → ContDiff ℝ ∞ ⇑F → ∃ d₀ > 0, ∃ K > 0, Shock.Fredholm.Gevrey.Recovers b m F d₀ K
@Shock.Fredholm.Gevrey.fixed_bounds : ∀ {m : ℝ},
  1 < m →
    ∀ {F : Shock.Fredholm.BVelocity},
      Shock.Fredholm.shock m F → ContDiff ℝ ∞ ⇑F ∧ ∃ C > 0, ∃ A > 0, ∃ δ > 0, Shock.Fredholm.Gevrey.Bounds (⇑F) m C A δ
@Shock.Fredholm.Gevrey.taylor_series : ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X]
  [CompleteSpace X] {f : ℝ → X} {C A : ℝ},
  ContDiff ℝ ∞ f →
    0 < C →
      0 < A →
        (∀ (n : ℕ), 0 < n → ∀ (x : ℝ), ‖iteratedDeriv n f x‖ ≤ C * ↑n.factorial * A ^ n) →
          ∀ (x₀ x : ℝ),
            A * |x - x₀| < 1 → HasSum (fun n => ((↑n.factorial)⁻¹ * (x - x₀) ^ n) • iteratedDeriv n f x₀) (f x)
@Shock.Fredholm.Gevrey.analytic_curve : ∀ {m : ℝ},
  1 < m → ∀ {F : Shock.Fredholm.BVelocity}, Shock.Fredholm.shock m F → AnalyticOnNhd ℝ (⇑F) Set.univ
Shock.Fredholm.Gevrey.centred_reference : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∃ A > 0,
      ∀ᶠ (m : ℝ) in Shock.Fredholm.weakMach,
        ∀ (F : Shock.Fredholm.BVelocity),
          Shock.Fredholm.shock m F →
            (∃ z,
                F = Shock.Fredholm.weakReference b m + (Shock.Fredholm.position z).toBCF ∧
                  ‖Shock.Fredholm.position z‖ ≤ A * (m - 1) ^ 2) ∧
              ‖F - Shock.Fredholm.weakReference b m‖ ≤ A * (m - 1) ^ 2 ∧
                ∀ (y : ℝ),
                  ‖Shock.Fredholm.Gevrey.stretch m (⇑F) y -
                        Shock.Fredholm.Gevrey.stretch m (⇑(Shock.Fredholm.weakReference b m)) y‖ ≤
                    A * (m - 1) ^ 2
Shock.Fredholm.Gevrey.reference_phase_bound : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∃ C > 0,
      ∃ R > 0,
        ∀ᶠ (m : ℝ) in Shock.Fredholm.weakMach,
          ∀ (z : Shock.Fredholm.KineticDomain),
            ‖Shock.Fredholm.position z‖ ≤
              C *
                (|Shock.Fredholm.density ((Shock.Fredholm.position z) 0)| +
                  R / (m - 1) * ‖(Shock.Fredholm.referenceLine b m) z‖)
Shock.Fredholm.Gevrey.translated_phase : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (q : Shock.Fredholm.Moments), Shock.Fredholm.moments (b q) = q) →
    ∃ ε₀ > 0,
      ∃ r > 0,
        ∃ K > 0,
          ∀ (m : ℝ),
            0 < m - 1 →
              m - 1 ≤ ε₀ →
                ∀ (F : Shock.Fredholm.BVelocity),
                  Shock.Fredholm.shock m F →
                    ∀ s ∈ Set.Icc 0 r,
                      ∀ (z : Shock.Fredholm.KineticDomain),
                        ‖Shock.Fredholm.position z‖ ≤
                          K *
                            (|Shock.Fredholm.density
                                  (Shock.Fredholm.Gevrey.stretch m (⇑(Shock.Fredholm.position z)) s)| +
                              ‖(Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)) z‖ / (m - 1))
Shock.Fredholm.Gevrey.slab_bound : ∀ (b : Shock.Fredholm.Lifting),
  (∀ (p : Shock.Fredholm.Moments), Shock.Fredholm.moments (b p) = p) →
    ∀ {a M : ℝ},
      1 < a →
        a ≤ M →
          ∃ C > 0,
            ∀ m ∈ Set.Icc a M,
              ∀ (F : Shock.Fredholm.BVelocity),
                Shock.Fredholm.shock m F →
                  ‖F‖ ≤ C ∧
                    ∀ (z : Shock.Fredholm.KineticDomain),
                      ‖z‖ ≤
                        C * (‖(Shock.Fredholm.kinetic (Shock.Fredholm.shockField b F)) z‖ + ‖SpatialRegularity.Akin z‖)
@Shock.Fredholm.Gevrey.recover_phase : ∀ {m r d : ℝ},
  0 < m - 1 →
    0 < r →
      ∀ {F : Shock.Fredholm.BVelocity},
        ContDiff ℝ ∞ ⇑F →
          ∀ (n : ℕ) {c : Shock.Fredholm.Velocity},
            (∀ (x : ℝ), ‖Shock.Fredholm.Gevrey.u (m - 1) (⇑F) n x - c‖ ≤ d) →
              ∃ s ∈ Set.Icc 0 r,
                ↑(n + 1) *
                    |Shock.Fredholm.density
                        (Shock.Fredholm.Gevrey.stretch m (Shock.Fredholm.Gevrey.u (m - 1) (⇑F) (n + 1)) s)| ≤
                  2 * ‖Shock.Fredholm.density‖ / r * d
@Shock.Fredholm.Gevrey.uniform_bounds : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ A > 0,
        ∃ δ > 0,
          ∀ m ∈ Set.Ioc 1 M,
            ∀ (F : Shock.Fredholm.BVelocity),
              Shock.Fredholm.shock m F → ContDiff ℝ ∞ ⇑F ∧ Shock.Fredholm.Gevrey.Bounds (⇑F) m C A δ
@HardSphereShock.gevrey_decay : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ A > 0,
        ∃ δ > 0,
          ∀ m ∈ Set.Ioc 1 M,
            ∀ (F : ℝ → HardSphereShock.V → ℝ),
              HardSphereShock.IsProfile m F →
                HardSphereShock.Phase m F →
                  ∀ (n : ℕ),
                    1 ≤ n →
                      ∀ (x : ℝ) (v : HardSphereShock.V),
                        HardSphereShock.W v * |iteratedDeriv n (fun y => F y v) x| ≤
                          C * ↑n.factorial * (A * (m - 1)) ^ n * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))
@HardSphereShock.analytic_profile : ∀ {m : ℝ},
  1 < m →
    ∀ (F : ℝ → HardSphereShock.V → ℝ),
      HardSphereShock.IsProfile m F →
        HardSphereShock.Phase m F → ∀ (v : HardSphereShock.V), AnalyticOnNhd ℝ (fun x => F x v) Set.univ
'HardSphereShock.existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.weak_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.exponential_localization' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.classical_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.derivative_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shock.Fredholm.Gevrey.centred_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shock.Fredholm.Gevrey.translated_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shock.Fredholm.Gevrey.analytic_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.gevrey_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'HardSphereShock.analytic_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
Shock has 4697 declarations in 296 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
HardSpheres has 390 declarations in 30 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
OAI has 3675 declarations in 96 modules. Transitive axioms [Quot.sound, Classical.choice, propext].
```

</details>

<details>
<summary>Compiled declaration comparison</summary>

`lake env lean --run audit/Compare.lean` · [Plain text](audit/gevrey/comparison.txt)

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
Identical theorem type HardSphereShock.analytic_profile
Identical theorem type HardSphereShock.gevrey_decay
Matched 68 elaborated declarations, 31 definition bodies and all 21 targets.
```

</details>

<details>
<summary>Negative tests</summary>

`lake env python3 audit/negative.py` · [Plain text](audit/gevrey/negative.txt)

```text
Negative test rejected axiom as expected. Local axiom InjectedAxiom
Shock.lean:9:8: warning: declaration uses `sorry`
Negative test rejected placeholder as expected. Unexpected transitive axiom sorryAx in InjectedHole
```

</details>

<details>
<summary>Fresh kernel replay and final status</summary>

`LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Shock` · [Plain text](audit/gevrey/replay.txt)

```text
replaying Shock with --fresh
Shock passed the fresh kernel replay. All checks passed.
```

</details>

<details>
<summary>Standalone statement audit</summary>

`lake env lean audit/Phase1.lean` · [Plain text](audit/gevrey/phase1.txt)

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
contDiff_omega_iff_analyticOnNhd.{u, uE, uF} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type uE}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} :
  ContDiff 𝕜 ω f ↔ AnalyticOnNhd 𝕜 f Set.univ
@gevrey_decay : ∀ {M : ℝ},
  1 < M →
    ∃ C > 0,
      ∃ A > 0,
        ∃ δ > 0,
          ∀ m ∈ Set.Ioc 1 M,
            ∀ (F : ℝ → V → ℝ),
              IsProfile m F →
                Phase m F →
                  ∀ (n : ℕ),
                    1 ≤ n →
                      ∀ (x : ℝ) (v : V),
                        W v * |iteratedDeriv n (fun y => F y v) x| ≤
                          C * ↑n.factorial * (A * (m - 1)) ^ n * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))
@analytic_profile : ∀ {m : ℝ},
  1 < m → ∀ (F : ℝ → V → ℝ), IsProfile m F → Phase m F → ∀ (v : V), AnalyticOnNhd ℝ (fun x => F x v) Set.univ
Checked 68 declarations in Challenge, including generated declarations.
Axioms apart from the listed theorem placeholders [Quot.sound, Classical.choice, propext]
Only these 21 theorem bodies use sorryAx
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
  HardSphereShock.gevrey_decay
  HardSphereShock.analytic_profile
Phase A audit passed. No local axioms or placeholders in definitions or types.
```

</details>

<details>
<summary>Proof paths and independence checks</summary>

`lake env lean --run audit/Paths.lean` · [Plain text](audit/gevrey/paths.txt)

```text
Shock.strong_shock → Shock.Fredholm.physical_existence
Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.slab_compact → Shock.isCompact_phased_profiles
Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.sonic_limit_full → Shock.sonic_limit
Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Fredholm.arbitrary_amplitude → Shock.Fredholm.global_existence → Shock.Fredholm.Phi_index → Shock.Fredholm.physical_index
Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Fredholm.arbitrary_amplitude → Shock.Fredholm.global_existence → Shock.Fredholm.Continuation.crossing → Shock.Fredholm.Continuation.trap_half_level → Shock.Fredholm.Continuation.parity_contradiction
Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.slab_compact → Shock.isCompact_phased_profiles → Shock.local_profile_compactness → Shock.UniformMoments.compactness → Shock.UniformWeight8.compactness → Shock.LocalLimit.entire → Shock.EntropyInequality.rigid
Shock.EntropyInequality.rigid → Shock.Fluxes.equilibrium
Shock.EntropyInequality.rigid → Shock.balance_of_dissipation
Shock.EntropyInequality.rigid → Shock.Fluxes.equilibrium → Shock.equilibrium_parameters → Shock.equilibrium_shape
Shock.EntropyInequality.rigid → Shock.Fluxes.equilibrium → Shock.equilibrium_parameters → Shock.equilibrium_shape → Shock.DetailedBalance.positive
Shock.EntropyInequality.rigid → Shock.Fluxes.equilibrium → Shock.equilibrium_parameters → Shock.equilibrium_shape → Shock.DetailedBalance.log_form → Shock.Fredholm.invariant_polynomial
Shock.weak_profile_uniqueness → Shock.Fredholm.exhaustive_weak
Shock.weak_profile_uniqueness → Shock.Fredholm.weak_exhaustive
Shock.weak_profile_uniqueness → Shock.Assembly.sonic_limit_full → Shock.sonic_limit
HardSphereShock.existence → Shock.strong_shock
HardSphereShock.existence → Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Fredholm.arbitrary_amplitude → Shock.Fredholm.global_existence → Shock.Fredholm.Phi_index
HardSphereShock.existence → Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.slab_compact → Shock.isCompact_phased_profiles → Shock.local_profile_compactness → Shock.uniform_moments → Shock.uniform_density
HardSphereShock.existence → Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.slab_compact → Shock.isCompact_phased_profiles → Shock.local_profile_compactness → Shock.uniform_moments → Shock.Profile.recover_fourth
HardSphereShock.existence → Shock.strong_shock → Shock.Fredholm.physical_existence → Shock.Assembly.slab_compact → Shock.isCompact_phased_profiles → Shock.local_profile_compactness → Shock.uniform_moments → Shock.uniform_density → Shock.density_point → Shock.short_intervals
HardSphereShock.weak_uniqueness → Shock.weak_profile_uniqueness
HardSphereShock.weak_uniqueness → HardSphereShock.IsProfile.to_internal
HardSphereShock.weak_uniqueness → HardSphereShock.invariant_of_unique
HardSphereShock.weak_uniqueness → Shock.weak_profile_uniqueness → Shock.Fredholm.exhaustive_weak → Shock.Fredholm.fixed_neighborhood_unique
HardSphereShock.weak_uniqueness → Shock.weak_profile_uniqueness → Shock.Assembly.sonic_limit_full → Shock.sonic_limit
HardSphereShock.weak_uniqueness → HardSphereShock.invariant_of_unique → HardSphereShock.IsProfile.isometry → HardSphereShock.Q_isometry
HardSphereShock.exponential_localization → Shock.exponential_localization
HardSphereShock.exponential_localization → HardSphereShock.IsProfile.to_internal
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.endControl
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.uniformEntry
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.shockResidual
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.endControl → Shock.Fredholm.Localization.weakEndControl → Shock.Fredholm.reference_inverse
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.uniformEntry → Shock.Fredholm.Localization.weakEntry → Shock.Fredholm.exhaustive_weak
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.uniformEntry → Shock.Fredholm.Localization.weakEntry → Shock.Assembly.sonic_limit_full
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.uniformEntry → Shock.Fredholm.Localization.awayEntry → _private.Shock.Localization.Entrance.0.Shock.Fredholm.Localization.slabTail → Shock.Assembly.slab_compact
HardSphereShock.exponential_localization → Shock.exponential_localization → Shock.Fredholm.Localization.oriented → Shock.Fredholm.Localization.shockResidual → _private.Shock.Localization.Residual.0.Shock.Fredholm.Localization.weightedKinetic → _private.Shock.Localization.Residual.0.Shock.Fredholm.Localization.weightedResidual → Shock.Fredholm.Localization.windowGraph
HardSphereShock.classical_solution → SpatialRegularity.spatial_regularity
HardSphereShock.classical_solution → SpatialRegularity.SmoothDecay.physical
HardSphereShock.classical_solution → HardSphereShock.source_regular
HardSphereShock.derivative_decay → SpatialRegularity.spatial_regularity
HardSphereShock.derivative_decay → SpatialRegularity.SmoothDecay.pointwise
SpatialRegularity.spatial_regularity → SpatialRegularity.reconstruct_decay
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → Shock.Fredholm.Localization.oriented
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → SpatialRegularity.orbit_from_ends → SpatialRegularity.smooth_weighted_orbit
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → SpatialRegularity.orbit_from_ends → SpatialRegularity.smooth_weighted_orbit → SpatialRegularity.kinetic_shift → Shock.Fredholm.full_line_fredholm
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → SpatialRegularity.orbit_from_ends → SpatialRegularity.smooth_weighted_orbit → SpatialRegularity.kinetic_shift → SpatialRegularity.smooth_shift → SpatialRegularity.split
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → SpatialRegularity.orbit_from_ends → SpatialRegularity.smooth_weighted_orbit → SpatialRegularity.kinetic_shift → SpatialRegularity.smooth_shift → SpatialRegularity.smooth_curve
SpatialRegularity.spatial_regularity → SpatialRegularity.profiles_orbit → SpatialRegularity.orbit_from_ends → SpatialRegularity.smooth_weighted_orbit → SpatialRegularity.kinetic_shift → SpatialRegularity.Akin_injective → Shock.Fredholm.transport_injective
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.analytic_of_factorial
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.fixed_recovery
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.weighted_end
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.analytic_of_factorial → Shock.Fredholm.Gevrey.taylor_series
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.fixed_recovery → Shock.Fredholm.Gevrey.pair_bound
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.factorial_bounds → Shock.Fredholm.Gevrey.factorial_majorant
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.fixed_recovery → Shock.Fredholm.Gevrey.pair_bound → SpatialRegularity.split
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.factorial_bounds → _private.Shock.Gevrey.Bounds.0.Shock.Fredholm.Gevrey.normalized_bounds → Shock.Fredholm.Gevrey.differentiated
HardSphereShock.analytic_profile → Shock.Fredholm.Gevrey.analytic_physical → Shock.Fredholm.Gevrey.analytic_curve → Shock.Fredholm.Gevrey.fixed_bounds → Shock.Fredholm.Gevrey.factorial_bounds → _private.Shock.Gevrey.Bounds.0.Shock.Fredholm.Gevrey.normalized_bounds → Shock.Fredholm.Gevrey.quadratic
No proof dependency from HardSphereShock.analytic_profile to Shock.Fredholm.Gevrey.translated_phase.
No proof dependency from HardSphereShock.analytic_profile to Shock.Fredholm.Gevrey.unweighted.
No proof dependency from HardSphereShock.analytic_profile to Shock.Fredholm.Gevrey.slab_bound.
No proof dependency from HardSphereShock.analytic_profile to HardSphereShock.gevrey_decay.
Shock.Fredholm.Gevrey.fixed_recovery → Shock.Fredholm.full_line_fredholm
Shock.Fredholm.Gevrey.fixed_recovery → SpatialRegularity.Akin_injective
Shock.Fredholm.Gevrey.fixed_recovery → Shock.Fredholm.Gevrey.pair_bound → SpatialRegularity.split
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.pointwise
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.unweighted
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.weighted_end
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.unweighted → Shock.Fredholm.Gevrey.translated_phase
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.unweighted → Shock.Fredholm.Gevrey.slab_bound
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.unweighted → Shock.Fredholm.Gevrey.recover_phase
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.factorial_bounds → Shock.Fredholm.Gevrey.factorial_majorant
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.factorial_bounds → _private.Shock.Gevrey.Bounds.0.Shock.Fredholm.Gevrey.normalized_bounds → Shock.Fredholm.Gevrey.normalized_graph
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.factorial_bounds → _private.Shock.Gevrey.Bounds.0.Shock.Fredholm.Gevrey.normalized_bounds → Shock.Fredholm.Gevrey.differentiated
HardSphereShock.gevrey_decay → Shock.Fredholm.Gevrey.uniform_bounds → Shock.Fredholm.Gevrey.factorial_bounds → _private.Shock.Gevrey.Bounds.0.Shock.Fredholm.Gevrey.normalized_bounds → Shock.Fredholm.Gevrey.quadratic
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.reference_phase_bound
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.centred_reference
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.reference_lip
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.reference_phase_bound → Shock.Fredholm.reference_inverse
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.centred_reference → Shock.Fredholm.starting_shock
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.centred_reference → Shock.Fredholm.exhaustive_weak
Shock.Fredholm.Gevrey.translated_phase → Shock.Fredholm.Gevrey.centred_reference → Shock.Assembly.sonic_limit_full
Shock.Fredholm.Gevrey.slab_bound → Shock.Assembly.slab_compact
Shock.Fredholm.Gevrey.slab_bound → Shock.Fredholm.Gevrey.compact_pair
Shock.Fredholm.Gevrey.slab_bound → Shock.Fredholm.kinetic_cont
Shock.Fredholm.Gevrey.slab_bound → Shock.Fredholm.Gevrey.compact_pair → Shock.Fredholm.Gevrey.pair_bound → SpatialRegularity.split
Shock.Fredholm.Gevrey.weighted_end → Shock.Fredholm.Localization.endControl
Shock.Fredholm.Gevrey.weighted_end → Shock.Fredholm.Localization.oriented
Shock.Fredholm.Gevrey.weighted_end → _private.Shock.Gevrey.Weighted.0.Shock.Fredholm.Gevrey.window_test → Shock.Fredholm.Localization.windowGraph
```

</details>
