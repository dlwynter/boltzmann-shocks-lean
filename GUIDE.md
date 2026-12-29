# Hard-sphere shocks in the full velocity space

This Lean 4 project proves existence of stationary hard-sphere Boltzmann shocks at every finite Mach number above one and uniqueness up to translation for sufficiently weak shocks. Every centered profile is exponentially localized and real analytic in the spatial variable. The velocity variable ranges over $\mathbb R^3$. No profile or competing profile is required to have a velocity symmetry.

## Results

The public theorems are in [Shock/Solution.lean](Shock/Solution.lean).

- **`HardSphereShock.existence`** gives, for every $m>1$, a centered profile that is strictly positive at every point and has the prescribed mass, three momentum and energy fluxes on every spatial slice.
- **`HardSphereShock.weak_uniqueness`** gives one $b>1$ such that for each $1<m<b$ there is a unique centered profile $F$. Every profile $G$ admits exactly one $s\in\mathbb R$ with $G(x+s,v)=F(x,v)$. The centered profile is invariant under every linear isometry fixing $e_3$, including reflections.

The following results apply to **every centered profile** for $1<m\le M$, for each fixed $M>1$. Write $W(v)=(1+\lVert v\rVert^2)^4$.

- **`HardSphereShock.exponential_localization`** bounds $W(v)\lvert F(x,v)-M_\pm(v)\rvert$ by $C(m-1)e^{-\delta(m-1)\lvert x\rvert}$ on the respective half-lines. One pair $C,\delta>0$ depending only on $M$ covers both sides.
- **`HardSphereShock.classical_solution`** gives $C^\infty$ smoothness of $x\mapsto F(x,v)$ and $v_3\partial_x F(x,v)=Q(F_x,F_x)(v)$ at every point, including $v_3=0$.
- **`HardSphereShock.derivative_decay`** bounds $W(v)\lvert\partial_x^n F(x,v)\rvert$ by $C e^{-\delta(m-1)\lvert x\rvert}$ for every $n\ge1$. Here $\delta>0$ depends only on $M$, and the approved statement allows $C$ to depend on $M,m,F,n$.
- **`HardSphereShock.gevrey_decay`** gives the quantitative estimate below with one choice of $C,A,\delta>0$ depending only on $M$. It holds at every $x$ and $v$ and simultaneously for every $n\ge 1$.

$$
W(v)\lvert\partial_x^nF(x,v)\rvert
\le C\,n!\,[A(m-1)]^n(m-1)\,e^{-\delta(m-1)\lvert x\rvert}.
$$

**`HardSphereShock.analytic_profile`** gives real analyticity in $x$ at every fixed velocity for every centered profile with $m>1$. The path $x\mapsto W F(x,\cdot)$ is analytic in the sup norm of $C_0(\mathbb R^3)$. This claim concerns spatial derivatives only.

A profile is a nonnegative function $F(x,v)$. Its weighted slices $(1+|v|^2)^4 F(x,v)$ belong to $C_0(\mathbb R^3)$, vary continuously in the sup norm and converge in that norm to the weighted upstream and downstream Maxwellians. For every $x<y$ and every $v$ the equation is
$$
v_3\big(F(y,v)-F(x,v)\big)=\int_x^y Q(F(z),F(z))(v)\,dz .
$$
The upstream density and temperature are one. Centering specifies that the density at zero equals the mean of the two end densities. The weak theorem puts no closeness condition on competitors.

[Challenge.lean](Challenge.lean) is the standalone Mathlib statement. It deliberately leaves the 21 theorem bodies open. [STATEMENT.md](STATEMENT.md) gives the mathematical dictionary, convergence justifications and changes from the sketch. The solution has its own copy of the definitions and [fourteen sanity proofs](Shock/Sanity.lean). Import the solution alone to use the proofs.

```lean
import Shock

#check HardSphereShock.existence
#check HardSphereShock.weak_uniqueness
#check HardSphereShock.exponential_localization
#check HardSphereShock.classical_solution
#check HardSphereShock.derivative_decay
#check HardSphereShock.gevrey_decay
#check HardSphereShock.analytic_profile
#print axioms HardSphereShock.gevrey_decay
#print axioms HardSphereShock.analytic_profile
```

## Build and verify

Use Lean `v4.34.1` via [elan](https://github.com/leanprover/elan), Lake, Bash and Python 3. The [manifest](lake-manifest.json) pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. A first run needs network access to fetch dependencies. In the extracted directory, run

```sh
sha256sum -c SHA256SUMS
./verify.sh --cache
```

The optional `--cache` flag fetches compiled Mathlib dependencies. Use `./verify.sh` with dependencies already available. For just the solution, run `lake build Shock`. The complete checks include a single-threaded fresh kernel replay, which takes longer than the declaration audit.

[verify.sh](verify.sh) performs the following checks.

1. [Source coverage](audit/coverage.py) checks the approved challenge digest, matching definitions and theorem headers, and reachability of every solution module. Lake builds the two roots independently.
2. The [statement audit](audit/Phase1.lean) allows explicit placeholders only in the specified theorem bodies. It checks the type of `classical_solution` and distinguishes the smoothness exponent `∞` from the analytic exponent `ω`. The [solution audit](audit/Verify.lean) rejects local axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. It checks generated declarations as well as named results.
3. The [compiled comparator](audit/Compare.lean) reads separate compiled modules through Lean's `readModuleData`. It compares declaration kind, universes, every elaborated type and all definition bodies. It uses `Expr.equal` after erasing only macro scopes on bound names. This accounts for the module-dependent internal name of an anonymous binder. Binder annotations, variable indices, constants and projections are retained. This is the local equivalent of the Palomar comparison.
4. The [proof path check](audit/Paths.lean) follows constants in proof bodies. It also checks that `analytic_profile` uses the fixed-profile argument and has no dependency on the translated phase estimate or `gevrey_decay`. The [negative tests](audit/negative.py) compile isolated copies of the root with an added axiom and an unfinished proof, respectively. Each must fail the real solution audit for the expected reason.
5. `LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Shock` replays the solution and its imports from an empty kernel environment.

## Proof guide

- [PlainProfile](Shock/PlainProfile.lean) proves that the plain class is exactly the internal profile class in the common weighted space. The pointwise grazing law follows from continuity of the source and the interval equation.
- [OBSTRUCTION.md](OBSTRUCTION.md) explains the failure of the old slice lower bounds. The new proof controls density by a tapered cubic test, entropy dissipation and the transport of restricted normal flux. Summing over thin normal slabs bounds the first moment before any high-speed loss estimate is used. [ProfileMoments](Shock/ProfileMoments.lean) closes the fourth-moment bound.
- [Theorem](Shock/Theorem.lean) assembles compactness and the sonic limit. The [five collision invariants](Shock/Fredholm/Invariants.lean) allow arbitrary transverse drift in a Maxwellian. The [flux equations](Shock/Roots.lean) eliminate it for the prescribed ends.
- [Liouville](Shock/Fredholm/Liouville.lean) and [Sonic](Shock/Fredholm/Sonic.lean) identify the five-dimensional kernel and its single sonic obstruction. [PhiDerivative](Shock/Fredholm/PhiDerivative.lean) gives total Fredholm index one. [Exhaustive](Shock/Fredholm/Exhaustive.lean) combines the regular weak start with the sonic limit.
- [Global](Shock/Fredholm/Global.lean) continues the weak solution by Sard's theorem and parity. [Main](Shock/Main.lean) supplies the internal theorems. [Isometry](Shock/Isometry.lean) uses covariance and phased uniqueness to deduce invariance.
- [Localization](Shock/Localization.lean) combines the frozen inverse estimate with uniform entry into the end neighborhoods. A translated logistic weight lets the estimate absorb the small far-field error with a rate proportional to $m-1$.
- [Inverse](Shock/Spatial/Inverse.lean) constructs the split left inverse $HB+K\mathcal A=I$. [Orbit](Shock/Spatial/Orbit.lean) applies the inverse function theorem to weighted translation differences. [Spatial](Shock/Spatial.lean) proves `SpatialRegularity.spatial_regularity` in the full weighted norm, then passes to physical point values. [Solution](Shock/Solution.lean) differentiates the interval law at all velocities.

### Analyticity of a fixed profile

Write $\varepsilon=m-1$ and let $G(y)=W F(y/\varepsilon,\cdot)$ in the weighted representation. At $y=\varepsilon x$ the normalized spatial derivative is

$$
u_n(x) = \frac{\partial_y^n G(\varepsilon x)}{\varepsilon n!}
=\frac{\partial_x^n (W F)(x,\cdot)}{\varepsilon^{n+1} n!}.
$$

For a graph element $z=(h,(Th)')$, $T$ is multiplication by $v_3/\langle v\rangle$. The two operators are
$$
\mathcal A z=Th,\qquad
B_F z=(Th)' + b J h - L(WF,h).
$$
Here $J$ is the vector of five fluxes, $b$ is a fixed right inverse of the source moment map, and $L$ is the linearization of the stored collision operator. We write $B_F u_n$ for its action on the graph element with value $u_n$.

1. [Derivatives](Shock/Gevrey/Derivatives.lean) puts $u_n$ in the transport graph for $n\ge1$ using the qualitative decay at orders $n$ and $n+1$. The differentiated equation is $B_F u_n=\varepsilon R_n$. The five conserved fluxes cancel the correction in $B_F$.
2. [Quadratic](Shock/Gevrey/Quadratic.lean) differentiates the collision operator on the increment about $x$. In the bilinear Leibniz bound, the terms of orders $0$ and $n$ vanish. Division by factorials gives
   $\|R_n(x)\|\le \|L/2\|\sum_{j=1}^{n-1}\|u_j(x)\|\,\|u_{n-j}(x)\|$.
   At order one the sum is empty.
3. [Pair](Shock/Gevrey/Pair.lean) uses $HB_F+K\mathcal A=I$ for this profile. The graph norm controls the transported value at the next order because $\partial_x u_n=\varepsilon(n+1)u_{n+1}$. The constants here can depend on the profile.
4. [Weighted](Shock/Gevrey/Weighted.lean) applies the frozen end estimate to a logistic window centered at the point of evaluation. Its logarithmic derivative is small enough to absorb. This recovers the exponential weight with one rate for all orders.
5. [Majorant](Shock/Gevrey/Majorant.lean) uses $D_{n+1}=\alpha\beta^n\mathrm{Cat}_n$, where $\mathrm{Cat}_n$ is the $n$th Catalan number. Its recurrence matches the convolution and $\mathrm{Cat}_n\le 4^n$. [Bounds](Shock/Gevrey/Bounds.lean) applies this estimate by strong induction.
6. [Taylor](Shock/Gevrey/Taylor.lean) bounds the Banach-valued integral remainder for derivatives bounded by $C n! B^n$. At distance $h$ from the center this gives $C(n+1)(Bh)^{n+1}$, which tends to zero for $Bh<1$. [Analytic](Shock/Gevrey/Analytic.lean) applies this to the weighted profile. Continuous linear evaluation at each velocity gives the public result.

### Uniform constants down to Mach one

The uniform proof uses the same factorial induction with two different estimates for recovering a derivative from its equation.

- **Near Mach one.** [Phase](Shock/Gevrey/Phase.lean) identifies every centered profile with the already centered weak solution. The centering shift is exactly zero. In stretched coordinates the solution differs from $P_\varepsilon$, the weak reference, by at most $C_0\varepsilon^2$ in the weighted sup norm. The reference has Lipschitz constant at most $D\varepsilon$. Translating the graph test by $s/\varepsilon$ introduces the difference $G(\cdot+s)-P_\varepsilon$, bounded by $C_0\varepsilon^2+D\varepsilon |s|$ in norm. The weak inverse has a factor $1/\varepsilon$ only on the source. Taking $r$ and then $\varepsilon_0$ small absorbs the perturbation for every $0\le s\le r$. For a graph element $z$ with value $h$ and density functional $\ell$, the resulting estimate is

$$
\|h\|_\infty \le K\left(\left|\ell\big(h(s/\varepsilon)\big)\right|
                  + \frac{\|B_Fz\|_\infty}{\varepsilon}\right).
$$

- **Density recovery.** [Unweighted](Shock/Gevrey/Unweighted.lean) applies the scalar mean value theorem to the preceding normalized derivative on $[0,r]$ in the stretched coordinate. The phase value at some $s$ is bounded by $2\|\ell\|d/(nr)$ when the previous derivative is bounded by $d$ modulo a constant. At order zero we subtract the upstream slice $W M_-/\varepsilon$ from $u_0$. The $\varepsilon$ in the differentiated equation cancels the source loss.
- **On a compact slab.** [Slab](Shock/Gevrey/Slab.lean) makes the pair estimate uniform. A lower bound for $(B_F,\mathcal A)$ persists with a factor of two in a neighborhood of each profile. Continuity of $B_F$ and compactness of the centered family give one bound for the entire slab. This argument permits multiple profiles at the same Mach number.

[Uniform](Shock/Gevrey/Uniform.lean) chooses all three constants before the Mach number, profile, derivative order or point. The resulting estimate also implies convergence of the weighted Taylor series when $A(m-1)|x-x_0|<1$. The proof of `analytic_profile` works independently with its own per-profile constants.

[REPORT.md](REPORT.md) records this extension and its verification. The [previous report](REPORT-spatial.md) documents the earlier localization and smoothness results. [CHANGES.md](CHANGES.md) and [PROGRESS.md](PROGRESS.md) describe the earlier full-space refactor.

## Credits

This project extends Dominic Wynter’s checked axisymmetric hard-sphere project. Its proof architecture builds on earlier BGK formalizations. AI systems contributed to the mathematical arguments, Lean proofs and documentation. The high-velocity comparison in [HighVelocity](HardSpheres/HighVelocity.lean) adapts Lemma 4.1 of Zhu, [arXiv 2612.02164](https://arxiv.org/abs/2612.02164).

The project uses Mathlib, OpenAI's collision geometry and analysis, and Project Navi's Sard formalization. [Vendor provenance](vendor/README.md) identifies upstream revisions, the previously modified OpenAI file and the two Apache 2.0 licenses. Both vendored trees are unchanged relative to the supplied project.
