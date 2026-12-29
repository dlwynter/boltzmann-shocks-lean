# Development history

The October and December milestones below refer to private work on the two Lean projects. The date for Kaiwen Jin’s work is the date of his public announcement. The date for Paata Ivanisvili's work is the date of the commits in his repository.

## From BGK to hard spheres

| Date in 2026 | Milestone |
| --- | --- |
| 28 October | The [BGK project](https://github.com/dlwynter/bgk-shocks-lean) reached [`BGK.largeShockExistence`](https://github.com/dlwynter/bgk-shocks-lean/blob/main/BGK/LargeShockExistence.lean#L19), giving shock profiles for every finite Mach number greater than one. |
| 15 December | The first hard-sphere formalization established existence for every finite Mach number greater than one in a class of axisymmetric profiles. The theorem in that version was `Shock.strong_shock`. |
| 21 December | The [full velocity space formulation](Shock/Plain.lean#L100) removed the symmetry assumption, including for competitors in the weak-shock uniqueness theorem. |
| 22 December | The [Gevrey estimates and spatial analyticity](Shock/Solution.lean#L106) were completed. This is the version of the Lean sources included here. |
| 22 December | [Paata Ivanisvili's repository](https://github.com/paatai/nazarov-problems) has commits with this date containing a separate [paper](https://github.com/paatai/nazarov-problems/blob/main/paper/boltzmann-shock-profiles/main.pdf) on existence at every Mach number for hard spheres and a class of cutoff kernels. We learned of it on 29 December. |
| 24 December (UTC) | [Kaiwen Jin publicly announced an existence argument](https://hexagonmath.org/2612.07595v1) for the hard-sphere problem at arbitrary finite Mach number. His announcement gives 24 December in UTC and 25 December in Beijing time. |

The Lean work was developed independently of Jin’s manuscript. The Lean proof was complete before we learned of Ivanisvili's paper. Jin's announcement and Ivanisvili's commits both preceded the public release of this repository.

## How the proofs are related

The hard-sphere argument adapts the continuation method from the BGK project. The high-velocity comparison in [HighVelocity.lean](HardSpheres/HighVelocity.lean) draws on Lemma 4.1 of [Yuzhe Zhu’s preprint](https://arxiv.org/abs/2612.02164).

| Step | Earlier BGK source | Hard-sphere Boltzmann source |
| --- | --- | --- |
| Compact parametrix | [CompactParametrix](https://github.com/dlwynter/bgk-shocks-lean/blob/main/BGK/CompactParametrix.lean) | [CompactParametrix](Shock/Fredholm/CompactParametrix.lean) |
| Finite-dimensional reduction | [FredholmParameterReduction](https://github.com/dlwynter/bgk-shocks-lean/blob/main/BGK/FredholmParameterReduction.lean) | [FredholmParameterReduction](Shock/Fredholm/Continuation/FredholmParameterReduction.lean) |
| Boundary parity | [CompactIntervalParity](https://github.com/dlwynter/bgk-shocks-lean/blob/main/BGK/CompactIntervalParity.lean) | [CompactIntervalParity](Shock/Fredholm/Continuation/CompactIntervalParity.lean) |

The projects have separate Lean toolchains and build independently. The Lean files, Lake configuration, verification scripts and archived logs here are unchanged from the Gevrey development. Its original README is preserved as the [proof guide](GUIDE.md).
