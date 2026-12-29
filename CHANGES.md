# Changes from the axisymmetric project

The original archive and its checksum manifest remain unchanged. The `Shock` root reaches every local solution module.

## Velocity space and statement

- `Shock/Weighted.lean` uses the full space $C_0(\mathbb R^3,\mathbb R)$ in stored coordinates. Both `Shock.axialSpace` and `Shock.Fredholm.axialSpace` are removed. `Y`, `Z` and `Fredholm.Velocity` share their underlying type. The distribution and source weights differ in physical coordinates.
- The velocity and path conversion maps from `Shock/Integration.lean` are removed. `Plain`, `PlainSpace` and `PlainProfile` provide the plain-function interface and prove the grazing law from the integrated equation. `Sanity` and `EndChecks` prove convergence, flux and normalization results.
- `Axial`, `Fredholm/Symmetry` and the symmetry parts of `Polarize` are omitted. `FrequencyBounds` and `Polarization` retain the analytic estimates. `Bilinear`, `Transport`, `Free`, `Fields`, `SourceOp`, `Advection` and `Extraction` no longer impose rotational closure. `LowerWeight` separates the change in physical weight from the flux correction.
- `Fredholm/Velocity`, `Streaming`, `StrictTail`, `Collision` and `Multipliers` act directly on the common space. `Fredholm/Source` and `CompactMinimum` isolate the velocity operations from later moment and stationarity arguments.
- `HardSpheres/Direct` collects definitions and estimates previously spread across `GainSplit`, `LinearGain`, `Quadratic`, `Frequency` and `Expansion`. The `OAI` and `TakensFormal` source trees have no further edits relative to the supplied archive.

## A priori bounds

The old `Projection` identities and the unrestricted `cone_floor` and `loss_floor` do not hold for every slice. [OBSTRUCTION.md](OBSTRUCTION.md) gives the counterexample, the profile argument and the file-by-file Lean proof map. `ProfileMoments` proves the corresponding uniform bounds. `HighStep` separates the large-speed comparison from basic extrema. `Shock.farInput` is the input cut in the splitting argument, distinct from the fixed high-speed set in `HighRecovery`.

## Collision invariants and the correction

- `Shock.Fredholm.Moments` is an ordered five-tuple. The order in the tangent coefficients, moment rows, fluxes and `Shock.psi` is mass, normal momentum, energy and the two transverse momenta. `Columns` uses `Fin 5` in this same order.
- In `Fredholm/Invariants` orthogonal additivity and the one-dimensional Jensen and quadratic identities give a common quadratic coefficient and three independent linear coefficients. `DetailedBalance.log_form` uses opposite velocities to exclude a nonnegative quadratic coefficient.
- `Equilibrium` first completes the square with an arbitrary vector center. The two transverse fluxes then equal the two transverse components of that center times the positive mass flux. `Fluxes.equilibrium` in `Roots` recovers the original end-state alternatives.
- `Fredholm/Lift` and `Columns` supply right inverses via positivity of the Gram forms. The test on the unit ball for polynomial coefficients suffices for the smooth compactly supported columns. `Residual` and `Linearization` now sum all five correction terms.

## Fredholm theory

- `Fredholm/Liouville` identifies the kernel of `L` with the five moment coefficients by a linear equivalence. The corrected equation still imposes zero flux. `TangentFlux` and `Sonic` show directly that the two extra equations force the shear coefficients to vanish for positive normal speed.
- `AcousticFlux` proves the flux identities at both sound speeds and at the common speed of the entropy and two shear directions. At the sonic state the corrected kernel is spanned by a single acoustic mode. The moment paths, chord and corrector in `EndPaths`, `Corrector` and `Projection` now have five entries.
- The high-velocity comparison, local compactness, two-end criterion, reference inverse and index homotopies act on the common full velocity space. `physical_index` and `Phi_index` refer to this space. `Fredholm/Projection` projects onto the sonic mode and is distinct from the discarded `Shock/Projection` on single slices.

## Compactness

- `SecondLaw` now precedes the moment argument, which uses the entropy budget. `Dissipation` separates the zero-cost lemma from `Rigidity`. The consequences `Profile.entire`, `sonic_unique` and `compactness_of_estimates` come after classification in `Holder`.
- `Theorem` combines the uniform estimates with local extraction, rigidity, classification and the entropy squeeze. The replacement of the two slice estimates is the essential analytic change.
- `Fredholm/Slab` gathers the slab and sonic predicates and the equivalences for the physical equation from `Interface`, `Exhaustive`, `Companion`, `SonicUniqueness`, `Physical` and `Translation`. `Assembly` identifies the end states, the phase and the slab image in the same path space. `sendProfile` now just reconstructs a physical path and retains its Mach parameter.

## Exhaustive weak start

`StartingSolution.signed_start` in the original file layout uses the full-space reference inverse. The Lean name is `Shock.Fredholm.signed_start`. `SonicInverse` treats the complement of one acoustic projection, including the entropy and both shear directions. The weighted argument in `WeightedSonic` and `SonicUniqueness` therefore controls differences without a decomposition in angles. The common sonic limit of all centered shocks supplies the neighborhood bound in `exhaustive_weak`. `ResidualZero` identifies the bounded residual equation in both directions.

## Continuation and plain statements

- The regular-value and parity proof in `Fredholm/Continuation` and its application in `Global` use a single regular starting fiber. No nondegeneracy of the strong shocks is assumed. `arbitrary_amplitude` and `physical_existence` retain strict positivity, the equation and all five conserved fluxes. Their old symmetry conjunct followed from membership in the old space and is omitted.
- `Shock/Main.lean` supplies `Shock.strong_shock` and `Shock.weak_profile_uniqueness`. The path equality `translate_eq` handles the order of addition in the two translation conventions. `Shock/Solution.lean` uses injectivity of `physicalPath` to transfer uniqueness of the real shift, including for profiles given only as plain functions.
- `Shock/Isometry.lean` proves `Q_isometry` by changing variables in both velocity and sphere measure. `IsProfile.isometry` and `Phase.isometry` preserve the whole class and centering for a map fixing the normal. `invariant_of_unique` then gives `AxisInvariant`. This applies to reflections as well as rotations.
- The solution copy of the plain definitions imports only the Mathlib modules it needs to keep fresh replay smaller. `Challenge.lean` continues to import `Mathlib` alone.

## File and declaration inventory

The solution keeps the two public internal shock theorems along with the plain-function interface. It omits auxiliary developments outside the requested proof, including Gaussian-weight refinements, the second-order chord expansion, alternative continuation wrappers and additional bordered estimates. The original archive retains those modules. The standalone challenge and all files in `audit/` are outside the solution libraries.

### Removed module paths

- Under `Shock/` the modules are `Axial`, `Checks`, `Cold`, `Continuation`, `Correction`, `Events`, `FixedSource`, `Fredholm`, `FreeEnds`, `Gaussian`, `GaussianLimit`, `Integration`, `Interpolation`, `Inverse`, `Polarize`, `Projection`, `Sharing`, `Tilt`, `Variation`.
- Under `Shock/Fredholm/` the modules are `BoundedCriterion`, `Companion`, `GraphEstimate`, `GraphStart`, `MixedGain`, `NormalizedRate`, `RankField`, `RegularNear`, `Remainder`, `SecondSecant`, `SonicVelocity`, `Symmetry`.

### Added module paths

- Under `HardSpheres/` the new module is `Direct`.
- Under `Shock/` the modules are `Assembly`, `Birth`, `Centered`, `Dissipation`, `EndChecks`, `FluxWindow`, `FrequencyBounds`, `HighRecovery`, `HighStep`, `Isometry`, `Loss`, `LowerWeight`, `Main`, `MaxwellFlux`, `MaxwellMoment`, `NormalFlux`, `Observables`, `PairEnergy`, `PathLimits`, `Plain`, `PlainProfile`, `PlainSpace`, `Polarization`, `Probe`, `ProfileMoments`, `RelativeEvents`, `Sanity`, `ShiftFlux`, `ShortIntervals`, `Solution`, `Taper`, `TaperAngular`, `TaperChange`, `TaperFlux`, `TaperPair`, `TaperPeak`, `VelocityShift`, `Weighted`.
- Under `Shock/Fredholm/` the modules are `CompactMinimum`, `Linearized`, `Slab`, `Source`.

### Changes to theorem names

- `Profile.first_of_bulk_three` supplies the first-moment estimate previously reached via `Fluxes.thin_change` and `Profile.first_flux`. `Fluxes.high_floor`, `Profile.high_cone_mass` and `Profile.recover_fourth` replace the high-speed uses of `Fluxes.cone_floor` and `Profile.recover`.
- The integrated balance law and `Fluxes.taper_coercive` supply the relative fourth-moment inequality in place of the unrestricted `Fluxes.cubic_loss` and `Fluxes.corrected`. `short_intervals`, `uniform_normal_flux`, `Profile.peak_strip` and `uniform_density` replace the older cold-slice and strip arguments.
- `translate_eq` replaces `Assembly.forward_translate`. The old conversion identities have no role on the common space. `HardSphereShock.Q_isometry` is a covariance theorem for arbitrary functions. It replaces the need for `collision_axial`.

The table compares names in source lines beginning with `theorem`, `lemma`, `def`, `abbrev`, `structure` or `class`, grouped by original file. Names are taken as written in the header. It omits names still used in another file as well as private, generated and attribute-prefixed declarations.

| Original module | Old source names |
|---|---|
| `Shock/Averages` | `Profile.average`, `Profile.average_density`, `Profile.window`, `moment_one_four` |
| `Shock/Axial` | `align`, `cross_axial`, `freq_axial` |
| `Shock/Bands` | `wedge_limit`, `wedge_step` |
| `Shock/Checks` | `Fluxes.cold_log`, `coldThreshold` |
| `Shock/Cold` | `Fluxes.cold`, `Fluxes.creation`, `Fluxes.warm_lower`, `coldCost`, `coldCost_nn` |
| `Shock/Continuation` | `compact_isolated_zeros`, `continuous_residual`, `continuous_waveResidual`, `referenceInverse`, `referenceInverse_spec`, `residual_profile_iff`, `residual_zero_iff`, `waveResidual`, `waveResidual_iff` |
| `Shock/Correction` | `Fluxes.corrected`, `Fluxes.second_square`, `corrected`, `corrected_cubic`, `eq_meas`, `equator`, `restricted_square`, `third_gain` |
| `Shock/Events` | `created_bound`, `reversed_bound`, `warm_int` |
| `Shock/Extrema` | `Profile.flux_bound`, `corrected_flux` |
| `Shock/First` | `Fluxes.thin_change`, `Profile.average_one`, `Profile.first_change`, `Profile.first_flux`, `thin`, `thin_flux`, `thin_meas` |
| `Shock/FixedSource` | `Parameters`, `continuous_fixedSource`, `fixedSource`, `fixedSource_bot`, `fixedSource_eq`, `fixedSource_top`, `input`, `input_ends`, `rhs`, `rhs_end`, `rhs_physical`, `right_defect` |
| `Shock/Fredholm/BoundedCriterion` | `Gas.sonic_bounded_obstruction`, `bounded_bordered_kernel`, `bounded_fredholm_iff`, `invertible_index_zero`, `residual_converse` |
| `Shock/Fredholm/Companion` | `CutoffCompact`, `cutReference`, `cut_cont`, `cut_ends`, `cutoff_to_slab`, `existence_from_companion`, `interpolateCut` |
| `Shock/Fredholm/GraphEstimate` | `graph_bordered_estimate`, `graph_norm_le`, `reference_control`, `scalar_cost`, `source_split_le` |
| `Shock/Fredholm/GraphStart` | `bilinearNorm`, `collisionLip`, `collisionLip_nn`, `collision_lip`, `perturb_graph_control`, `starting_graph` |
| `Shock/Fredholm/Liouville` | `ratio_axial` |
| `Shock/Fredholm/Maxwellian` | `axial_eq` |
| `Shock/Fredholm/MixedGain` | `children_measurable`, `gainProduct`, `gainProduct_majorant`, `integrable_gainProduct`, `linearGain_eq_twice`, `mixedGain`, `mixedGain_law`, `mixedGain_symm`, `mixedGain_weighted`, `onChildren`, `polarization`, `polarization_moments`, `polarization_source`, `sharp_mixed_gain` |
| `Shock/Fredholm/NormalizedRate` | `normalization_algebra`, `normalizedChord`, `normalized_chord_bound`, `normalized_crossing`, `normalized_direction`, `reference_drift_error`, `reference_exact_drift` |
| `Shock/Fredholm/RankField` | `rankField`, `rankField_action`, `rankField_criterion`, `rankField_end` |
| `Shock/Fredholm/RegularNear` | `near_kernel`, `regular_neighborhood` |
| `Shock/Fredholm/Remainder` | `QuadraticRemainder`, `QuadraticRemainder.map`, `amplitude_expansion`, `chord_expansion`, `downstream_expansion`, `projected_crossing`, `quadratic_remainder`, `rateRest`, `rateRest_limit`, `rate_second`, `sigma`, `sigma_pos`, `slowRate_expansion`, `upstream_expansion` |
| `Shock/Fredholm/SecondSecant` | `directionRest`, `direction_second`, `leftRest`, `leftSecond`, `left_second`, `rightRest`, `rightSecond`, `right_second`, `scaled_left_second`, `scaled_right_second`, `scaled_second`, `second`, `second_limit`, `second_limits`, `solve_second` |
| `Shock/Fredholm/SonicVelocity` | `shifted_velocity_inverse`, `sonic_velocity_dimensions`, `sonic_velocity_kernel`, `sonic_velocity_range`, `velocity_test` |
| `Shock/Fredholm/Symmetry` | `axial_isometry`, `collision_axial`, `invariant_frequency`, `invariant_gain`, `invariant_physical`, `physical_axial` |
| `Shock/Fredholm/Velocity` | `axialSpace`, `axialSpace_closed` |
| `Shock/FreeEnds` | `Free.bot`, `Free.constant`, `Free.limit`, `Free.physical`, `Free.top` |
| `Shock/Gaussian` | `tilt_high`, `uniform_gaussian` |
| `Shock/GaussianLimit` | `ExpBound`, `ExpBound.reference`, `ExpBound.sub`, `ExpLimit`, `exp_limit`, `gaussian_phased_subsequence` |
| `Shock/Integration` | `backwardPath`, `backward_apply`, `backward_forward`, `backward_norm`, `forward_apply`, `forward_backward`, `forward_norm`, `forward_translate`, `ofVelocity`, `of_norm`, `of_phys`, `of_to`, `toVelocity`, `to_norm`, `to_of`, `to_phys` |
| `Shock/Interpolation` | `compact_interpolation`, `interpolatedProfiles` |
| `Shock/Inverse` | `Solves.physical`, `Solves.unique` |
| `Shock/Peak` | `Profile.peak`, `Profile.strip_variation` |
| `Shock/Projection` | `Fluxes.cone_floor`, `Fluxes.inner`, `Fluxes.loss_floor`, `Fluxes.project` |
| `Shock/Recovery` | `Profile.cone_mass`, `Profile.fourth_upper`, `Profile.recover` |
| `Shock/Restricted` | `Fluxes.cubic_loss` |
| `Shock/Sharing` | `share`, `shareGain`, `shareLoss`, `share_average`, `share_bound`, `share_gain_bound`, `share_gain_eq`, `share_loss_bound`, `shares`, `shares_int`, `warm` |
| `Shock/Spaces` | `Weighted.axial_symm`, `axialSpace`, `axialSpace_closed` |
| `Shock/Theorem` | `Profile.density_interval`, `Profile.peak_bound` |
| `Shock/Tilt` | `tilt`, `tilt_error`, `tilt_frequencies`, `tilt_gain`, `tilt_pair`, `tilt_step`, `tilted` |
| `Shock/Transport` | `AxialField` |
| `Shock/Variation` | `Cubic.jump_bound` |
