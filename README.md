# Large-amplitude shock profiles for the hard-sphere Boltzmann equation

**Dominic Wynter** · Lean 4 formalization · Finite Mach numbers

For every real Mach number $m>1$, the main theorem gives a strictly positive, centred planar shock profile connecting the prescribed upstream and downstream Maxwellians. The profile class allows the full velocity space $\mathbb R^3$ and imposes no symmetry. Uniqueness up to translation is proved only for sufficiently weak shocks.

## Where to start

Read the [collision operator, end states and profile class](Shock/Plain.lean) alongside the [seven main theorems](Shock/Solution.lean). The [mathematical statements](STATEMENT.md) explain the definitions. The [proof guide](GUIDE.md) maps the argument to the Lean modules.

| Result | Lean declaration in `HardSphereShock` |
| --- | --- |
| Existence, strict positivity and the five prescribed fluxes at every $m>1$ | [`existence`](Shock/Solution.lean#L24) |
| Uniqueness up to translation and axial symmetry for $m$ sufficiently close to one | `weak_uniqueness` |
| Exponential convergence to the end states | `exponential_localization` |
| Pointwise equation, spatial smoothness and decay of spatial derivatives | `classical_solution`, `derivative_decay` |
| Uniform factorial bounds on spatial derivatives for $1<m\le M$, for each fixed $M>1$ | [`gevrey_decay`](Shock/Solution.lean#L106) |
| Real analyticity in the spatial variable at each fixed velocity | [`analytic_profile`](Shock/Solution.lean#L118) |

## How to check the proof

With [elan](https://lean-lang.org/install/), Bash and Python 3 installed, run the following from the repository root. The toolchain is Lean 4.34.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies.

```sh
bash verify.sh --cache
```

To build just the solution, run `lake build Shock`. To inspect the main declarations in a Lean file, use

```lean
import Shock

#check HardSphereShock.existence
#print axioms HardSphereShock.existence
#print axioms HardSphereShock.weak_uniqueness
#print axioms HardSphereShock.gevrey_decay
#print axioms HardSphereShock.analytic_profile
```

**Why does [Challenge.lean](Challenge.lean) contain 21 instances of `sorry`?** It is a separate statement file used to compare the intended theorem types with the solution. The solution root `Shock` does not import it. The seven main proofs are in [Solution](Shock/Solution.lean) and the fourteen checks of the definitions are in [Sanity](Shock/Sanity.lean). The [negative tests](audit/negative.py) deliberately introduce invalid declarations in temporary copies to test the audit.

The [verification script](verify.sh) builds the two targets separately, compares the elaborated declarations, audits transitive axioms and replays the solution in a fresh kernel. The [archived run](audit/gevrey/verify.txt) reports success. Its [axiom report](audit/gevrey/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for the solution. The archived reports document the development run. A reader can repeat the checks with the command above.

## Development and related work

This project grew out of Dominic Wynter’s [Lean formalization of large-amplitude BGK shocks](https://github.com/dlwynter/bgk-shocks-lean), completed privately in October 2026. The hard-sphere proof adapts the Fredholm reduction and global continuation argument developed for BGK.

After Yuzhe Zhu’s [preprint on the one-dimensional hard-sphere Boltzmann equation](https://arxiv.org/abs/2612.02164) appeared, Wynter asked whether Zhu’s estimates could be combined with the BGK continuation argument. The [high-velocity comparison](HardSpheres/HighVelocity.lean) adapts Lemma 4.1 of that preprint.

The first private Lean proof, completed on 15 December 2026, treated axisymmetric profiles. By 22 December the development covered the full velocity space and included spatial analyticity and uniform Gevrey estimates. The [development history](HISTORY.md) describes the successive results and links corresponding parts of the two proofs.

[Kaiwen Jin](https://hexagonmath.org/2612.07595v1) publicly announced an existence argument for arbitrary finite Mach number on 24 December 2026 (UTC). The Lean formalization was developed independently of Jin’s manuscript. Jin’s announcement preceded the public release of this formalization.

[Paata Ivanisvili's repository](https://github.com/paatai/nazarov-problems) contains a separate [AI-generated paper](https://github.com/paatai/nazarov-problems/blob/main/paper/boltzmann-shock-profiles/main.pdf), in commits dated 22 December 2026. It claims existence at every Mach number for hard spheres and for a class of cutoff kernels, with smoothness and Gaussian velocity tails for hard spheres. We learned of it on 29 December 2026, after the Lean proof here was complete. Those commits also precede the public release of this formalization.

The existence arguments differ. Jin and Ivanisvili both approximate the equation by finite systems on a lattice in the variables $(v_3,\lVert v\rVert^2)$, find a connecting orbit with a Conley index argument and pass to the limit. The proof here works with the full equation. It starts from the unique weak shock and continues to every Mach number using Fredholm theory, Sard's theorem and a parity argument, as in the earlier BGK project.

## AI involvement and review

Dominic Wynter directed the project. OpenAI Codex developed substantial parts of the mathematical argument and generated Lean proofs under his guidance. AI tools drafted the accompanying documentation. Human review of the estimates and of the correspondence between the formal statements and the mathematical problem is ongoing.

## Dependencies and citation

The project uses [Mathlib](https://github.com/leanprover-community/mathlib4), collision geometry and estimates from [OpenAI Mathematics](https://github.com/openai/math), and a formalization of Sard's theorem from Project Navi. See the [upstream revisions and licences](vendor/README.md) and the [Sard source notes](Shock/Fredholm/TakensFormal/PROVENANCE.md).

When citing a result, give the [software citation](CITATION.cff) and the exact release or commit you checked.
