# Hard-sphere shock profiles in the full velocity space

[Challenge.lean](Challenge.lean) states the problem in the namespace `HardSphereShock`. The approved statement retains its explicit theorem placeholders. The full-space proofs are in [Solution](Shock/Solution.lean) and [Sanity](Shock/Sanity.lean). Import `Shock` to use them.

## What the challenge asks

- **`existence`.** For every $m>1$, find a centred profile $F$ that is strictly positive at every $(x,v)$ and has the prescribed five fluxes at every $x$.
- **`weak_uniqueness`.** Find one $b>1$ such that, for every $1<m<b$, there is a centred, axis-invariant profile $F$. Every centred profile $G$ equals $F$. Every profile $G$ has exactly one real shift $s$ with $G(x+s,v)=F(x,v)$ for all $x,v$.

Both quantifiers over $G$ use the full class. Only the first requires centring. Neither assumes symmetry, strict positivity, prescribed fluxes or a bound on distance to a chosen shock. `AxisInvariant` occurs only in the conclusion for the weak profile.

For every centred profile, `exponential_localization` gives the approach to both end states, `classical_solution` gives smoothness in $x$ and the pointwise transport equation, and `derivative_decay` gives one exponential rate for all positive derivative orders. The [spatial dictionary](#exponential-localization-and-spatial-regularity) specifies the uniformity of each estimate. The [quantitative statements](#uniform-gevrey-decay-and-spatial-analyticity) give the scaled factorial bound in `gevrey_decay` and real analyticity in `analytic_profile`.

## Dictionary

Write $e_3=(0,0,1)$, $dv$ for Lebesgue measure, $F_x(v)=F(x,v)$ and $\langle v\rangle=(1+\lVert v\rVert^2)^{1/2}$. The subscript $x$ denotes a slice.

### Velocity and collision geometry

| Lean | Mathematics |
| --- | --- |
| `V` | Euclidean $\mathbb R^3$ with its usual inner product. |
| `S` | Unit sphere $\{\omega\in V:\lVert\omega\rVert=1\}$. |
| `sphereArea` | Surface area $d\sigma$ on $S$, of mass $4\pi$. |
| `axial v` | $v_3=v\cdot e_3$, the signed transport velocity. |
| `axis u` | $u e_3$. |
| `E v` | $1+\lVert v\rVert^2$. |
| `W v` | $E(v)^4=\langle v\rangle^8$. |
| `normalComponent v w ω` | $a=(v-w)\cdot\omega$, along the collision direction. |
| `scatterLeft v w ω` | $v'=v-a\omega$. |
| `scatterRight v w ω` | $w'=w+a\omega$. |
| `collisionKernel v w ω` | $\lvert a\rvert$. |
| `rate v w ω` | $B(v,w,\omega)=\lvert a\rvert/(2\pi)$ on the whole sphere. |
| `gain g v` | $\displaystyle Q^+(g,g)(v)=\int_{V\times S} B(v,w,\omega)g(v')g(w')\,dw\,d\sigma(\omega)$ using the product measure. |
| `frequency g v` | $\displaystyle \nu_g(v)=\int_V\lVert v-w\rVert g(w)\,dw$. |
| `Q g v` | $Q(g,g)(v)=Q^+(g,g)(v)-g(v)\nu_g(v)$. |

### End states and observables

`maxwellian ρ u T` gives the following Maxwellian for density $\rho\ge0$, bulk velocity $u e_3$ and temperature $T>0$.

$$
M_{\rho,u,T}(v)=\frac{\rho}{(2\pi T)^{3/2}}
\exp\!\left(-\frac{\lVert v-u e_3\rVert^2}{2T}\right).
$$

Put $k=\max(1,m)$. At every Mach number in the five main theorems, $k=m$.

| Lean | Mathematics |
| --- | --- |
| `speed m` | Upstream speed $U=\sqrt{5/3}\,k$. |
| `compression m` | Downstream density $r=4k^2/(k^2+3)$. |
| `temperature m` | Downstream temperature $\theta=(5k^2-1)(k^2+3)/(16k^2)$. |
| `upstreamState m` | $M_-=M_{1,U,1}$. |
| `downstreamState m` | Rankine–Hugoniot partner $M_+=M_{r,U/r,\theta}$. |
| `density g` | $\displaystyle D(g)=\int_V g(v)\,dv$. |
| `flux φ g` | $\displaystyle J_\varphi(g)=\int_V v_3\varphi(v)g(v)\,dv$. |
| `Fluxes m g` | $J_1(g)=U$, $(J_{v_i}(g))_{i=1}^3=(U^2+1)e_3$, and $J_{\lVert v\rVert^2}(g)=U(U^2+5)$. The energy test uses the full squared speed. |

For $M_{\rho,u,T}$ the three flux expressions are $\rho u$, $\rho(u^2+T)e_3$ and $\rho u(u^2+5T)$. Substitution of the two triples gives the same five components. `end_state_fluxes` also asks for $D(M_-)=1$ and $D(M_+)=r$.

### Profile class and conclusions

`WeightedC0 g` means $g$ is continuous and for each $\varepsilon>0$ there is $R>0$ such that $W(v)\lvert g(v)\rvert\le\varepsilon$ whenever $\lVert v\rVert\ge R$. Equivalently, $Wg\in C_0(V)$. Write $Y$ for that space of physical functions $g$ with norm $\lVert Wg\rVert_\infty$.

`WClose g h ε` means $W(v)\lvert g(v)-h(v)\rvert\le\varepsilon$ for **every** $v$. For $g,h\in Y$ this is exactly $\lVert g-h\rVert_Y\le\varepsilon$.

`IsProfile m F` is a proposition on a plain function `F : ℝ → V → ℝ`. Its six fields are simultaneous requirements.

| Field | Requirement |
| --- | --- |
| `weighted` | $F_x\in Y$ at every $x$. |
| `cont_x` | For every $x$ and $\varepsilon>0$ some $\delta>0$ gives `WClose` between $F_y$ and $F_x$ at tolerance $\varepsilon$ whenever $\lvert y-x\rvert<\delta$. |
| `left_limit` | For every $\varepsilon>0$ some $R\in\mathbb R$ gives `WClose` between $F_x$ and $M_-$ at tolerance $\varepsilon$ for every $x\le R$. |
| `right_limit` | For every $\varepsilon>0$ some $R\in\mathbb R$ gives `WClose` between $F_x$ and $M_+$ at tolerance $\varepsilon$ for every $x\ge R$. |
| `nonneg` | $F(x,v)\ge0$ at every point. |
| `equation` | $\displaystyle v_3[F(y,v)-F(x,v)]=\int_x^y Q(F_z,F_z)(v)\,dz$ for every $x<y$ and every $v$, including $v_3=0$. |

`Phase m F` centres the shock by $D(F_0)=(1+r)/2$. `AxisInvariant F` means $F(x,Rv)=F(x,v)$ for all $x,v$ and all real linear isometric equivalences $R$ fixing $e_3$. The action on $e_3^\perp$ is the full orthogonal group $O(2)$, including reflections. Equality of profiles is equality of functions at every point.

### Exponential localization and spatial regularity

Fix $M>1$. Each statement applies to every $1<m\le M$ (`m ∈ Ioc 1 M`) and every centred profile $F$ satisfying `IsProfile m F` and `Phase m F`. No velocity symmetry is assumed.

**`exponential_localization`.** There are $C,\delta>0$ depending only on $M$ such that for all $x\in\mathbb R$ and $v\in V$,

$$
\begin{aligned}
x\le 0 &\implies W(v)\lvert F(x,v)-M_-(v)\rvert
  \le C(m-1)e^{-\delta(m-1)\lvert x\rvert},\\
0\le x &\implies W(v)\lvert F(x,v)-M_+(v)\rvert
  \le C(m-1)e^{-\delta(m-1)\lvert x\rvert}.
\end{aligned}
$$

Both estimates hold at $x=0$. The same constants work for both ends, all allowed Mach numbers and all centred profiles. Uniformity in $v$ gives the corresponding estimates in the norm of $Y$.

**`classical_solution`.** For every $v\in V$, `ContDiff ℝ ∞ (fun x => F x v)` means that $x\mapsto F(x,v)$ is $C^\infty$. Its derivative `deriv (fun y => F y v) x` satisfies the classical equation at every $(x,v)$, including $v_3=0$.

$$
v_3\,\partial_x F(x,v)=Q(F_x,F_x)(v).
$$

**`derivative_decay`.** One $\delta>0$ depending only on $M$ works for every $m,F$ above and every integer $n\ge 1$. For each such $m,F,n$ there is a $C>0$ such that for all $x\in\mathbb R$ and $v\in V$,

$$
W(v)\lvert\partial_x^n F(x,v)\rvert
  \le C e^{-\delta(m-1)\lvert x\rvert}.
$$

The rate constant $\delta$ may differ from the one in `exponential_localization`. The prefactor $C$ may depend on $M,m,F,n$. Smoothness in `classical_solution` ensures that `iteratedDeriv n (fun y => F y v) x` gives the actual $n$th spatial derivative at every point.

### Uniform Gevrey decay and spatial analyticity

Both statements use the full centred class given by `IsProfile m F` and `Phase m F`.

**`gevrey_decay`.** For each $M>1$ there are $C,A,\delta>0$ depending only on $M$. For every $1<m\le M$, every centred profile $F$, every integer $n\ge 1$, every $x\in\mathbb R$ and every $v\in V$,

$$
W(v)\lvert\partial_x^n F(x,v)\rvert
  \le C\,n!\,[A(m-1)]^n(m-1)\,e^{-\delta(m-1)\lvert x\rvert}.
$$

The same three constants work at every derivative order. Lean coerces `n.factorial` to a real number. For fixed $n$ the prefactor is $C A^n n!(m-1)^{n+1}$. The order-zero estimates for the differences from the end states are in `exponential_localization`.

**`analytic_profile`.** For every $m>1$, every centred profile $F$ and every fixed $v\in V$, the function $x\mapsto F(x,v)$ agrees with a convergent real power series on a neighbourhood of each $x_0\in\mathbb R$. This is `AnalyticOnNhd ℝ (fun x => F x v) Set.univ`. The statement concerns the spatial variable alone.

With `open scoped ContDiff`, Mathlib's `contDiff_omega_iff_analyticOnNhd` identifies this predicate with `ContDiff ℝ ω (fun x => F x v)`. The exponent `ω` is the outer top of `WithTop ℕ∞`. The exponent `∞` in `classical_solution` is the embedded top of `ℕ∞` and denotes smoothness.

## Junk-value audit

The estimates below explain why the integrals have their ordinary meanings on the stated class. Each corresponding Lean sanity statement has a proof in [Sanity](Shock/Sanity.lean). No claim of convergence is made for arbitrary inputs to the raw function `flux` or for functions outside the specified bounds.

### Integrals

**Velocity bounds.** The tail condition for $\varepsilon=1$ bounds $W\lvert g\rvert$ off a ball. Continuity bounds it on the remaining compact closed ball. Thus `weighted_bound` supplies $C\ge0$ with $\lvert g(v)\rvert\le C/W(v)$. For each integer $0\le j\le3$,

$$
\int_V \frac{\lVert w\rVert^j}{W(w)}\,dw
=4\pi\int_0^\infty \frac{t^{j+2}}{(1+t^2)^4}\,dt <\infty .
$$

At zero the integrand is $O(t^{j+2})$ and at infinity it is $O(t^{j-6})$. This covers the largest power needed, $j=3$.

**Angular integral.** Mathlib's `Measure.toSphere_apply_univ` gives $3$ times the volume of the unit ball, hence $4\pi$. The rate is continuous on this compact sphere and bounded by $\lVert v-w\rVert/(2\pi)$, as required by `rate_integrable`. Integrating the absolute cosine over the sphere gives $2\pi$. This yields `rate_normalization`, including $v=w$ where the integrand is zero.

**Gain and frequency.** Fix $v$. For $\omega\in S$, expansion of the two squares gives
$\lVert v'\rVert^2+\lVert w'\rVert^2=\lVert v\rVert^2+\lVert w\rVert^2$. Consequently

$$
E(v')E(w')\ge 1+\lVert v'\rVert^2+\lVert w'\rVert^2\ge E(w),
\qquad W(v')W(w')\ge W(w).
$$

The absolute gain integrand is at most $C^2(\lVert v\rVert+\lVert w\rVert)/(2\pi W(w))$. For the frequency the bound is $C(\lVert v\rVert+\lVert w\rVert)/W(w)$. Both integrands are continuous, and the estimates with $j=0,1$ and finite sphere area give absolute integrability. `collision_integrable` asks for both results even for signed continuous $g$ under the weighted bound alone. Multiplication by the finite scalar $g(v)$ gives the loss term.

**Density and fluxes.** The integrands for density, mass flux, each momentum flux and energy flux have absolute bounds $C\lVert v\rVert^j/W(v)$ with $j=0,1,2,3$, respectively, since $\lvert v_i\rvert\le\lVert v\rVert$. `observables_integrable` lists precisely these integrands. They cover all uses in `Phase`, `Fluxes` and `end_state_fluxes`.

**Maxwellians and the Gaussian check.** At $T>0$ a translated Gaussian times $W$ is continuous and tends to zero at infinity (`maxwellian_weighted`). This covers both end states and `maxwellian_equilibrium`. Conservation of the sum of velocities and of the sum of squared speeds preserves the Maxwellian product, so angular normalization gives equilibrium. The input of `gain_normalization` is $g(v)=e^{-\pi\lVert v\rVert^2}=M_{1,0,1/(2\pi)}(v)$. At zero $g(0)=1$, and equilibrium gives the check $Q^+(g,g)(0)=\nu_g(0)=4\pi\int_0^\infty t^3e^{-\pi t^2}\,dt=2/\pi$.

**Spatial integral.** `source_regular` assumes only `weighted` and `cont_x`. Near any fixed $x$, the tolerance $1$ in `cont_x` gives $W\lvert F_z\rvert\le C_x+1$ using the bound for $F_x$. It also follows from `cont_x` that $F_z(w)\to F_x(w)$ for each $w$ as $z\to x$. The preceding gain and frequency bounds with $C=C_x+1$ give integrable majorants independent of nearby $z$. Dominated convergence makes $z\mapsto Q(F_z,F_z)(v)$ continuous for fixed $v$. It is therefore interval integrable on every finite interval, before any use of `equation`. For $x<y$, Lean's oriented interval integral against real volume agrees with the usual integral from $x$ to $y$. Endpoint conventions do not affect its value.

### Divisions, powers and limits

- The divisors $2$ in `Phase` and $3/2$, $3$ in the sound speed, $2\pi$ in `rate` and $\pi$ in `gain_normalization` are positive. The radicand $5/3$ is positive.
- Since $k\ge1$, $k^2+3$ and $16k^2$ are positive. So are $4k^2$ and $5k^2-1$. Thus $r$ and $\theta$ are positive (`end_parameters_pos`), including wherever `downstreamState` uses $U/r$.
- Every use of `maxwellian` has $T=1$, $T=\theta$, or an explicit hypothesis $T>0$. Both $2T$ and $(2\pi T)^{3/2}$ are strictly positive. The exponent `(3 : ℝ) / 2` is a real quotient. The powers $2$ and $4$ on norms, $k$ and $E$ use natural exponents.
- $W\ge1$ everywhere. This justifies recovering a physical function from its weighted value. No formula divides by the normal velocity, a density of an unknown profile or the collision frequency.
- The velocity tail condition is equivalent to convergence to zero along the cocompact filter, since closed balls are compact and every compact subset of $V$ is bounded. Continuity of $g$ and of $Wg$ are equivalent by positivity and continuity of $W$.
- Each spatial $\delta$ or end threshold $R$ works simultaneously for all velocities. Using tolerance $\varepsilon/2$ turns the non-strict bound into a strict one. All these limits specify their values explicitly.
- For each fixed velocity, `classical_solution` supplies differentiability at every order under exactly the hypotheses of `derivative_decay`. This rules out reliance on default values of `deriv` or `iteratedDeriv`. Differentiating the interval law with a fixed left endpoint gives the equation even at grazing velocities.

### Types and coercions

- `S` is a set used as a subtype. Coercing $\omega$ to `V` in `collisionKernel` or a scattering map takes its underlying unit vector. For `p : V × S` the projections are the partner velocity and the unit direction. `volume.prod sphereArea` fixes their product measure. All other velocity integrals use the Euclidean volume instance, and the spatial variable has real Lebesgue measure.
- Evaluating `v i` uses the coordinate function of the Euclidean vector. `Fin.last 2` is index $2$ of `Fin 3`, the third coordinate. `EuclideanSpace.single` places a real scalar at precisely that coordinate. `inner ℝ` and `•` are the real dot product and scalar multiplication.
- `R : V ≃ₗᵢ[ℝ] V` acts via its underlying function. A linear isometry of this finite-dimensional space to itself is injective and hence onto, so equivalences cover every required isometry. `Ioo 1 b` is the open real interval. `∃!` quantifies over real shifts. The field names of `IsProfile` are distinct from the definitions used in subsequent fields.

## Comparison with the original project

**The symmetry restriction is removed.** In the original `Shock/Spaces.lean` a `Shock.Path` stores a bounded continuous path of weighted slices in `Shock.Y`. Each stored slice belongs to `Shock.axialSpace 8`, which identifies values at equal normal coordinate and equal norm. The Fredholm representation imposed the same restriction separately. `IsProfile` uses neither subspace. There is no assumption of invariance on $F$ or on competitors $G$.

**The weighted topology is unchanged.** The dictionary from physical to stored values is $H(x)(v)=W(v)F(x,v)$. Its inverse is `Shock.phys`, division by $W$. Multiplication by $W$ identifies $Y$ isometrically with $C_0(V)$. The first four fields give a continuous $Y$-valued path with the stated two norm limits. Such a path is bounded by the limits on its two tails and by compactness on the intervening closed interval. Conversely, norm continuity and those limits give exactly the uniform bounds in the fields.

In the notation of `Shock/Ends.lean` let $\chi(x)=\max(0,\min(1,(x+1)/2))$ and $F_{\rm ref}(x)=(1-\chi(x))M_-+\chi(x)M_+$. This is a continuous $Y$-valued path equal to its end states for $x\le-1$ and $x\ge1$ respectively. The first four fields are therefore equivalent to $F-F_{\rm ref}\in C_0(\mathbb R;Y)$. Nonnegativity and balance are the remaining fields.

**The equation still holds at grazing velocities.** `Shock.Equation` in `Shock/Spec.lean` records both `balance` and `grazing`. When $v_3=0$, `IsProfile.equation` forces the integral of the continuous source to vanish on every interval. A nonzero value would give a short interval on which the source is bounded away from zero with one sign, contradicting that identity. This is the content of `grazing`. Thus the separate original field follows from the other conditions, and the reverse implication simply uses `balance`.

**The physical conventions agree.** The product measure, $1/(2\pi)$ normalization, gain minus frequency loss, end states, nonnegativity, centring, strict positivity in existence and all five flux values agree with `HardSpheres/Spec.lean`, `HardSpheres/Quadratic.lean`, `Shock/Maxwell.lean`, `Shock/Spec.lean` and `Shock/Integration.lean`. The original `translate G s` evaluates at $s+x=x+s$. The weak result extends uniqueness to all competitors and adds invariance of the centred witness.

## Deviations from `Challenge_sketch.lean`

1. **Change of meaning only for $m<1$.** `speed`, `compression` and `temperature` use $\max(1,m)$ as in the original. Below one both end states now equal the sonic Maxwellian $M_{1,\sqrt{5/3},1}$. This also affects the derived predicates `IsProfile`, `Phase` and `Fluxes` there. It avoids zero denominators at $m=0$ and nonpositive downstream temperatures for small Mach arguments. For $m\ge1$ all three formulas equal the sketch's. Neither main theorem nor any requested sanity theorem changes meaning.
2. **Equivalent velocity tail condition.** `WeightedC0` spells out the $\varepsilon$–radius condition to make the uniform tail explicit. The compactness argument above gives the equivalence with `Tendsto`. The unused opens `Filter` and `Topology` were removed.
3. **Named kernel.** `collisionKernel` names the absolute normal component in `rate` to expose the model definition. Unfolding gives the sketch's expression.
4. **Seven added sanity statements.** `rate_integrable` covers angular integration. `weighted_bound` connects each slice to the collision estimate. `observables_integrable` covers density and all flux tests. `source_regular` certifies the spatial integral independently of balance. `grazing` checks the original pointwise law. `end_parameters_pos` covers the Mach denominators and temperature. `maxwellian_weighted` puts the Gaussian inputs in the same class as the slices. None adds a profile field or a premise to either main theorem.
5. **Two further sanity statements requested at approval.** `compression_gt_one` requires $r>1$ whenever $m>1$. Indeed, $r-1=3(m^2-1)/(m^2+3)>0$ there. This distinguishes the end densities. `sonic_profile` requires the constant path $x\mapsto M_-(1)$ to satisfy `IsProfile 1`. At Mach one $r=\theta=1$, the end states coincide, and Maxwellian equilibrium makes both sides of the balance law zero.
6. **Editorial changes.** The draft instructions were replaced by scope and attribution, and headings, comments and line breaks were revised to clarify the domains and normalization. The namespace, sole import, six field declarations and seven requested theorem declarations are retained.

## Solution correspondence

[PlainSpace](Shock/PlainSpace.lean) identifies weighted pointwise bounds with the stored sup norm. [PlainProfile](Shock/PlainProfile.lean) proves `profile_iff` using a decaying deviation from the reference path. Every plain competitor gives an internal profile, including its grazing equation. [Assembly](Shock/Assembly.lean) proves the equivalence with the phased Fredholm equation for each $m>1$. The unphased implication `profile_data` supplies the hypotheses for translation to the centered shock.

[Isometry](Shock/Isometry.lean) transports the full equation using preservation of volume and sphere measure. The unique phased witness is thus invariant. [Solution](Shock/Solution.lean) transfers the two results back to plain functions, including uniqueness of the translating scalar by injectivity of `physicalPath`.

[Localization](Shock/Localization.lean) uses the five conserved fluxes for the full velocity class. The weak inverse estimate at either Maxwellian costs at most $K/(m-1)$. Uniform entry into a small end neighbourhood at distance $D/(m-1)$ and a translated logistic weight then give `exponential_localization`. Compactness supplies the bounds away from the sonic limit.

[Spatial](Shock/Spatial.lean) obtains a smooth curve in $Y$ from weighted translation differences. With $\kappa$ equal to half the localization exponent, `SpatialRegularity.spatial_regularity` controls the derivatives of every positive order in $Y$ at the same rate $\kappa$. Evaluation at $v$ has operator norm at most $1/W(v)$ in physical coordinates. This gives the pointwise conclusions without any loss in the weight.

[Analytic](Shock/Gevrey/Analytic.lean) proves `analytic_profile` via the split left inverse of the fixed profile. [Taylor](Shock/Gevrey/Taylor.lean) proves convergence to the curve in the Banach norm using the integral remainder on the unordered interval joining the centre and evaluation point. Evaluation by `SpatialRegularity.physAt` preserves analyticity.

[Uniform](Shock/Gevrey/Uniform.lean) proves `gevrey_decay` in the weighted space, then applies the same evaluation map. [Phase](Shock/Gevrey/Phase.lean) proves the translated phase estimate with a bounded coefficient on the density evaluation. [Slab](Shock/Gevrey/Slab.lean) covers the remaining compact interval of Mach numbers. [Bounds](Shock/Gevrey/Bounds.lean) combines the recovery estimates, weighted end control and a single factorial majorant.

## Checking the challenge

The project pins Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the directory containing `Challenge.lean`, run

```sh
lake exe cache get Mathlib
lake build Challenge
lake env lean audit/Phase1.lean
```

The read-only [audit](audit/Phase1.lean) checks every compiled declaration in `Challenge`. It permits the explicit proof placeholders only in the 21 named theorem bodies. It checks types separately and rejects local axioms. It checks the type of `classical_solution` using `ContDiff ℝ ∞` and verifies that `∞` is the image of the top of `ℕ∞` in `WithTop ℕ∞`, strictly below the analytic level. The audit checks both new theorem types, the real coercion of the factorial and the equivalence of `ContDiff ℝ ω` with `AnalyticOnNhd ℝ` on the whole line. See the [saved output](audit/gevrey/phase1.txt).

## Source attribution

The sphere, surface measure, normal component, scattering maps and angular kernel are inlined from [OpenAI's Boltzmann model](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/MathematicalPhysics/Boltzmann/Model.lean), with shortened velocity and sphere names and a new namespace. See the [Apache 2.0 license](vendor/LICENSE-OpenAI.txt). The normalized model, shock data and original comparison are from Dominic Wynter's supplied project. No files in its `OAI/` or `Shock/Fredholm/TakensFormal/` trees were modified.

## Checking the solution

Use `./verify.sh` to build and check both roots. The [compiled comparison](audit/gevrey/comparison.txt) covers all 68 declarations from the standalone module, including the 21 theorem types and 31 definition bodies. The structures, constructors and projections are included. [Compare.lean](audit/Compare.lean) reads the two sets of compiled declarations independently and ignores only module-specific macro scopes in bound names. The [solution audit](audit/gevrey/axioms.txt) also rejects imports of `Challenge`. See the [verification report](REPORT.md).
