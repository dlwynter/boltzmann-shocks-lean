# Where compactness uses velocity symmetry

The original `Shock/Projection.lean` contains a moment identity and two pointwise lower bounds on the collision frequency. They fail for strictly positive full-space slices satisfying **all five** prescribed fluxes. This affects the proposed deletion at M2 and the compactness proof at M5. It does not disprove the existence or uniqueness statements. There is no claim that the slice below occurs on a solution of the profile equation.

## The missing identity

Write $D=\int g$, $U=\mathrm{speed}(m)$ and $\nu_g(v)=\int |v-w|g(w)\,dw$ for physical, unweighted values. In the original file, `Fluxes.inner` (line 11) reflects $w$ around the normal axis and uses symmetry of $g$ to obtain

$$\int (v\cdot w)g(w)\,dw=v_3U.$$

The transverse momentum fluxes prescribe $\int w_3w_i g(w)\,dw=0$ for $i=1,2$. They do not prescribe $\int w_i g(w)\,dw$. The first half of `Fluxes.project` (line 43) therefore loses a transverse term. Its second half, $U-Dv_3\le\nu_g(v)$, still follows by integration of $w_3-v_3\le |w-v|$.

## One explicit slice

Take $m=3/\sqrt{5/3}>1$, so $U=3$. Let $M(\rho,b,T)$ denote the Gaussian with total mass $\rho$, mean $b$, and covariance $T I$. For $N>0$ set

$$g_N=M(3/2,2e_3,2)+M(N,e_1,1/N).$$

Both terms are positive. Multiplication by $\langle v\rangle^8$ gives a continuous function vanishing at infinity. The mass, momentum vector and energy flux of a Gaussian are $\rho b_3$, $\rho(b_3 b+T e_3)$ and $\rho b_3(|b|^2+5T)$ respectively. The fluxes are thus

| Component | Mass | Momentum | Energy |
|---|---:|---:|---:|
| First Gaussian | 3 | $9e_3$ | 42 |
| Second Gaussian | 0 | $e_3$ | 0 |
| Prescribed total | 3 | $10e_3$ | 42 |

Yet $\int w_1g_N(w)\,dw=N$. At $v=e_1$ we have $v_3=0$ and $|v|=1$. For $r\ge0$, $r\le r^2+1/4$. The mean squared distances to $v$ in the two Gaussians are $11$ and $3/N$. Consequently

$$\nu_{g_N}(e_1)\le (3/2)(11+1/4)+3+N/4.$$

At $N=256$ the upper bound is $83.875$, whereas $D=257.5$. This contradicts each required lower bound at that same velocity.

| Original result in `Shock/Projection.lean` | Required lower bound |
|---|---:|
| `Fluxes.project`, first inequality | $D$ |
| `Fluxes.cone_floor` (line 72) | $D/2$ |
| `Fluxes.loss_floor` (line 85) | $63D/64$ |

## Why the integrated estimate also needs a new proof strategy

An integral over velocities cannot simply replace the pointwise argument. In the following asymptotic argument let $N\to\infty$. For any measurable set $s$, the cubic loss is bounded by

$$\iint |v|^3 |v-w| g_N(v)g_N(w)\,dv\,dw
\le \left(D\int |v|^6 g_N(v)\,dv\right)^{1/2}
     \left(\iint |v-w|^2 g_N(v)g_N(w)\,dv\,dw\right)^{1/2}
=O(N^{3/2}).$$

The sixth moment is $O(N)$ by Gaussian scaling. In the double integral of squared distances the second Gaussian paired with itself contributes $N^2(6/N)$, the cross terms are $O(N)$, and the first Gaussian paired with itself contributes a constant. Meanwhile $\int_s |v|^4 g_N(v)\,dv$ grows at least linearly for both the whole space and the equatorial cone $|v_3|\le|v|/512$. Indeed a fixed small ball about $e_1$ lies inside the cone, has $|v|\ge 1/2$ and captures an asymptotic fraction one of the second Gaussian.

* `Shock/Restricted.lean:80`, `Fluxes.cubic_loss`, requires a lower bound of order $N^2$ for each of these losses, since the pressure is fixed at 10.
* `Shock/Correction.lean:94`, `Fluxes.corrected`, bounds the change of the sum of the two tests above by $-D M_4/16+2^{44}P^2$. Nonnegative gain bounds the change below by minus the two losses. These bounds are incompatible for large $N$.
* `Shock/First.lean:24`, `Fluxes.thin_change`, also fails. Take the allowed bound $B=\int |v_3|g_N\le\sqrt{DP}$. Its right side $32BD-D M_1/4$ is eventually negative of order $N^2$, while the zeroth loss is $O(N^{3/2})$ by the same distance estimate.

The corrected test feeds the spatial bounds in `Extrema` and `Averages`. Independently, `Shock/Recovery.lean:28` uses the cone bound on actual profiles.

## Why a direct substitution fails

The exact vector projection gives $D|v|^2-v\cdot\int w g(w)\,dw\le |v|\nu_g(v)$. The missing transverse contribution can be as large as the leading term. Translating velocities by a transverse mean $b$ changes the transverse flux to $-U b$ and the energy flux to $U(U^2+5)+U|b|^2$. The same fixed-flux estimates do not apply in the translated frame. Averaging over rotations does not commute with the quadratic collision operator.

A replacement would have to use further information, for example a profile-level bound on tangential drift from transport and dissipation, or control of centered moments coupled to the flux equations. Assuming a vanishing transverse mean for every slice would narrow the approved class. No such condition has been added.

# Profile-level replacement

The estimates below replace the slice argument at the profile level. Sections 1–6 give the paper argument. The [shorter entropy proof](#a-shorter-entropy-argument-for-the-same-density-estimate) and the [restricted flux argument](#restricted-flux-version-used-for-the-peak) give the variant used in Lean. They work in physical distance and use an average over collision partners. Only the estimates on this latter route enter the formal proof. Neither route assumes symmetry.

**Order of estimates in Lean.** First control the density on short intervals using a tapered cubic test and the entropy budget. Then bound the absolute normal flux and the density maximum. If $R$ bounds density and $C$ bounds $Z_3=\int |v_3||v|^3 f$, summing the slabs $|v_3|\le 4^{-n}$ gives
$$M_1\le B_1=C+R+192R^2.$$
Only now use $\nu_f(v)\ge\rho|v|-M_1$. On $|v|\ge4B_1$ this gives $\nu_f(v)\ge\rho|v|/2$ by $\rho\ge 5/8$. On the complementary ball, $M_4$ costs at most $(4B_1)^4R$. Absorbing the high-speed part of the cone at aperture $1/512$ yields $M_4\le1024C+2(4B_1)^4R$. This order avoids any use of the desired first moment in estimating the density or $Z_3$.

Fix a bounded Mach slab $1\le m\le M$. All constants below may depend on $M$ only, unless a dependence is indicated. Let $f=f(x,v)$ be a profile and write $z_v=v_3$. Integrals within a slice use its physical distribution. Put

$$\rho=\int f,\quad U=\int z_v f,\quad P=\int z_v^2 f=U^2+1,\quad H=\int z_v|v|^2f=U(U^2+5).$$

Here $1\le U\le C$, $P\le C$, $\int z_v v_\perp f=0$, and $\rho\ge U^2/P\ge5/8$. We use only these five conserved fluxes, the entropy budget $\int_{\mathbb R}\mathcal D\,dx\le C$, and the weak balance
$\partial_x\int z_v\psi f=\int\psi Q(f,f)$ for fixed measurable tests of at most cubic growth. The balance includes band indicators. All these tests have absolutely integrable transport and collision terms by the given weighted space. Spatial extrema can be taken on the compactified path including its two Maxwellian ends. End slices have zero collision term. These inputs precede the disputed loss estimates in the original argument.

## 1. A cubic test for relative speeds

Replace the discontinuous equatorial correction by the fixed test
$$
K=2^{18},\qquad
\Phi(v)=|v|^3+|v|^2(|v|-K|z_v|)_+
       =2|v|^3-D_K(v),\qquad
D_K(v)=|v|^2\min(|v|,K|z_v|).
$$

For two incoming velocities put $r=|v-w|$, $L=(|v|^2+|w|^2)^{1/2}$. Under the normalized hard-sphere angular law the two children are $p,q=(v+w\pm r\sigma)/2$ with $\sigma$ uniform on the unit sphere. This is the outgoing law of `Shock/Outgoing.lean`. It suffices to use the bounds $\Pr(|\sigma_3-c|\le t)\le 3t/2$ for $t\ge0$ and $\Pr(|\sigma_3|\ge1/2)\ge1/4$ from `height_probability`. Let
$$
B_\Phi(v,w)=\frac r2\,\mathbb E[\Phi(p)+\Phi(q)-\Phi(v)-\Phi(w)] .
$$
We claim the pointwise bound
$$
B_\Phi(v,w)\le -2^{-12}r^4+C_K(z_v^2|w|^2+z_w^2|v|^2). \tag{1}
$$

The cases $r=0$ or $L=0$ are immediate. We have $r\le 2L$ and $|p|^2+|q|^2=L^2$. The chord bound in `Shock/Povzner.lean` gives
$$
\mathbb E(|p|^3+|q|^3)
\le \tfrac34 L^3+\tfrac14 L\,\mathbb E\big||p|^2-|q|^2\big|
\le\tfrac78 L^3,
$$
since the expectation of the absolute energy difference is $r|v+w|/2\le L^2/2$. The extra gain above the radial test is at most $6L^4/(Kr)$, since it is supported on $|z_p|\le L/K$ or $|z_q|\le L/K$ and the height bound gives probability at most $3L/(Kr)$ for each child.

Call the incoming pair nearly horizontal if $\max(|z_v|,|z_w|)\le\delta r$, where $\delta=1/(64K)$.

* If $r\ge L/512$, the expected sum of outgoing tests is at most $(7/8+1/64)L^3$. If $\min(|v|,|w|)\le L/8$, the larger speed is at least $31L/32$. The incoming sum is at least $(31/32)^3 L^3$. If the pair is nearly horizontal, the incoming sum is at least $(\sqrt 2-1/32)L^3$ since $|v|^3+|w|^3\ge L^3/\sqrt2$ and $D_K(v)+D_K(w)\le K\delta r L^2$. Either lower bound gives a deficit of at least $L^3/64$, sufficient for (1).
* If $r<L/512$ and the pair is nearly horizontal, $|p-v|,|q-w|\le r$. The doubled radial sum increases by at most $12L^2 r$. On $|\sigma_3|\ge1/2$, of probability at least $1/4$, both children have $|z|\ge r/8$ and at least one has speed $\ge L/2$. Consequently
$$\mathbb E[D_K(p)+D_K(q)]\ge (L^2/16)\min(L/2,Kr/8)\ge16 L^2 r.$$
The incoming penalty is at most $r L^2/64$. Thus the deficit exceeds $3L^2r$, also sufficient for (1).
* In every remaining case both speeds exceed $L/8$ and at least one normal component exceeds $\delta r$ in absolute value. Indeed a speed $\le L/8$ forces $r\ge(31/32-1/8)L$. On the ball of radius $L$, $\Phi$ is Lipschitz with constant $(6+K)L^2$ by its positive-part formula. Hence $B_\Phi\le(6+K)L^2r^2$ and the error term in parentheses in (1) is at least $\delta^2r^2L^2/64$. Taking $C_K=64(7+K)/\delta^2$ suffices.

This proves (1) even when both particles move rapidly in almost the same tangential direction. A sharp indicator in place of the taper would invalidate the Lipschitz estimate.

## 2. Centering and the flux bound

Set $b=(\rho^{-1}\int v_\perp f,0)$, $A_j=\int |v-b|^j f$, and $M_j=\int |v|^j f$. The center is used only in estimates at a fixed $x$. The test $\Phi$ does not move with $x$. The transverse fluxes give
$$
H+U|b|^2=\int z_v|v-b|^2 f\le\sqrt{P A_4},
\qquad |b|^4\le C A_4. \tag{2}
$$
In particular a large transverse drift requires a large centered fourth moment. With $\bar v=b+(U/\rho)e_3$, Jensen and $|a+c|^4\le8(|a|^4+|c|^4)$ give
$$
\iint |v-w|^4 f(v)f(w)\,dv\,dw
\ge \rho\int |v-\bar v|^4 f
\ge \rho A_4/8-U^4/\rho^2 .
$$
Also $M_2=\rho |b|^2+A_2\le C\rho\sqrt{A_4}$ by (2), $A_2\le\sqrt{\rho A_4}$ and the density floor. Write $J=\int z_v\Phi(v) f$. Symmetrizing the weak balance and applying (1) gives
$$
J'(x)\le -2^{-15}\rho A_4+2C_K P M_2+2^{-12}U^4/\rho^2
       \le \rho(C-cA_4),\qquad c>0 . \tag{3}
$$
The last step uses Young's inequality. The additive term is proportional to $\rho$, which is why a spatial interval of fixed physical length cannot yet be used.

For the endpoint control on $J$, a direct absolute-value bound would introduce the unknown absolute normal flux. Instead expand the radial part about $b$. For $h=v-b$,
$$
\big||b+h|^3-|b|^3-3|b|b\cdot h\big|\le 3(|b|+|h|)|h|^2
$$
by the Hessian bound $6|v|$ for $|v|^3$. The signed flux of the constant and linear terms combined is $-2U|b|^3$. The absolute flux of the remainder is at most $3|b|\sqrt{P A_4}+3A_4$. The penalty contributes at most $K\int z_v^2|v|^2f\le2K(P|b|^2+A_4)$. Thus
$$|J|\le C(1+A_4). \tag{4}$$
At either an interior maximum of $|J|$ or an end slice, the collision term for $\Phi$ is zero. If the maximum is zero, $J$ is identically zero. In each case (3) bounds $A_4$ at a maximizing slice and (4) gives a uniform bound for $|J|$ everywhere.

Use $ds=\rho(x)\,dx$ from now on. Equivalently, choose physical intervals $[a,b']$ by prescribing $\int_a^{b'}\rho\,dx$. This is possible in either direction since $\rho$ is continuous with a positive lower bound. Integrating (3), on every interval $I$ of $s$-length at most one,
$$
\int_I A_4\,ds\le C,\qquad \int_I d\,ds\le C,\qquad d=\mathcal D/\rho . \tag{5}
$$
No upper bound on $\rho$ has been used.

## 3. An entropy estimate for relative velocities

Write $d\Gamma=f(v)f(w)\,r\,dv\,dw\,d\mathbb P(\sigma)$ for the incoming collision measure in outgoing-direction coordinates. For any measurable $0\le h(v,w)\le1$, and any $T>0$,
$$
\int h(p,q)\,d\Gamma
 \le e^{8T+1}\int h(v,w)\,d\Gamma+\mathcal D/T . \tag{6}
$$
Indeed put $a=f(v)f(w)$, $a'=f(p)f(q)$. If $a>e^{8T+1}a'$ then $a-a'\ge a/2$ and $(a-a')\log(a/a')/4\ge Ta$. Otherwise $T(a-e^{8T+1}a')\le0$. Multiply by $h(p,q)$ and integrate against the collision kernel. Pre/post exchange turns the term with $a'$ into the incoming $h(v,w)$ integral. This is the penalty argument in `Cold.lean` with an arbitrary bounded pair test. The entropy convention at zero also gives the inequality by extension. The estimate is trivial at infinite dissipation.

Put $Z=\int |z_v|f$ and $I_1=\iint r f(v)f(w)\,dv\,dw$. Use $T=1$ and $h=\mathbf1_{\{|z_v-z_w|\ge r/2\}}$. Its outgoing probability is at least $1/4$ for $r>0$. On its incoming support, $r\le 2|z_v-z_w|$. Consequently
$$
I_1/4\le 4 e^9 \rho Z+\mathcal D . \tag{7}
$$
The same test multiplied by $\min(r,1)$ gives
$$
\tfrac14\iint r\min(r,1) f(v)f(w)\,dv\,dw
 \le 8 e^9\rho P+\mathcal D , \tag{8}
$$
since $r\min(r,1)\le r^2\le4(z_v-z_w)^2$ on its support and $\iint(z_v-z_w)^2 f(v)f(w)=2\rho P-2U^2$. Relative speed is conserved. For $r>1$ use $r^2\le r^4$ and $\iint r^4 f(v)f(w)\le16\rho A_4$. The variance identity
$$A_2=\frac1{2\rho}\iint r^2 f(v)f(w)+U^2/\rho$$
therefore gives
$$ A_2\le C(1+d+A_4). \tag{9}$$

## 4. Density at a good slice

For each finite $L_0\ge1$, we claim
$$A_4+d\le L_0\quad\Longrightarrow\quad \rho\le C(L_0). \tag{10}$$
Let $A_2\le L_1$ by (9). Choose $0<\eta<1<R_0$ with $\eta L_1+L_0/R_0\le1/2$. In the shifted energy flux (2), the absolute contributions from $|v-b|<\eta$ and $|v-b|>R_0$ are bounded by $\eta A_2$ and $A_4/R_0$. Since $H\ge1$, the annulus $\eta\le |v-b|\le R_0$ carries mass at least $a_0=1/(2R_0^3)$. The ball $|w-b|\le\eta/2$ carries mass at least $\rho-4L_1/\eta^2$. If $\rho\ge8L_1/\eta^2$ the latter is at least $\rho/2$.

Use (6) with
$$h(v,w)=\mathbf1_{\{r\le 2R_0,\ |z_v|\ge\eta/32,\ |z_w|\ge\eta/32\}}.$$
For an annulus-ball pair, $\eta/2\le r\le 2R_0$. Either child has probability at most $3(\eta/32)/r\le3/16$ of missing the normal threshold. Hence the outgoing integral is at least $c_0\rho$ with $c_0=a_0\eta/8$. The incoming integral is at most $2R_0(32^2P/\eta^2)^2$ by normal pressure, uniformly in $\rho$. Take $T=2L_0/c_0$ in (6), so $\mathcal D/T\le c_0\rho/2$. This proves (10), including the alternative of small density. The truncation $r\le 2R_0$ is essential to this short reverse bound.

## 5. Replacing `First.lean` and the peak argument

The signed test $\operatorname{sgn}(z_v)$ has flux $Z$. Both total gain and total loss are $I_1$. Thus (7) and balance yield, in optical length,
$$
|dZ/ds|\le 2 I_1/\rho\le32e^9 Z+8d. \tag{11}
$$
By (5), each interval $[s-1,s]$ contains a point where $A_4+d$ is at most a fixed finite constant. At this point (10) and $Z^2\le\rho P$ bound $Z$. Integrating (11) from that point to $s$ and using the entropy budget gives $Z\le B$ everywhere, with $B\ge1$. One can avoid Grönwall by using intervals of fixed length $\ell=1/(64e^9)$, applying (10) with the correspondingly larger threshold from (5), and absorbing $\tfrac12\sup Z$. The supremum is finite for each individual compactified trajectory.

Let $R=\sup_x\rho(x)$ for this one profile. The old `Profile.slab_mass` survives because it only needs the normal projection $U-\rho z_v\le\nu_f(v)$. It gives
$$\int_{|z_v|\le t}f\,dv\le48R^2t \quad (0<tR\le1/2). \tag{12}$$
Choose a finite point with $\rho\ge R/2$. At most $R/8$ mass lies below $|z_v|=1/(512R)$ by (12), and at most $R/8$ lies above $|z_v|=8B/R$ by the bound on $Z$. On one of the two signs the intermediate band therefore has mass at least $R/8$. The absolute normal flux in this fixed sign band is at least $a=1/4096$.

Use the positive sign band looking backwards or the negative sign band looking forwards. In the direction of particle travel the increase of the absolute band flux per unit $s$ is bounded above by the band gain divided by $\rho$. By `slab_gain` this is at most $3(8B/R)\rho\le24B$. Loss has the favorable sign. On the indicated interval of length $\ell_0=a/(48B)$ adjacent to the peak, this flux is therefore at least $a/2$. Since it is at most $(8B/R)\rho$, throughout that interval $\rho\ge aR/(16B)$. Apply (5) to find a good slice on this interval with threshold depending only on $\ell_0$ and the slab constants. By (10) its density is uniformly bounded, proving a uniform upper bound $R\le R_*$. This step uses the slow normal transport in a strip. It needs no bound for the absolute first velocity moment.

## 6. Replacing `Restricted.lean` and `Recovery.lean`

By (2), $M_4\le 8(A_4+\rho |b|^4)\le C A_4$ now that $R_*$ is known. Thus (5) gives a bound on $\int_I M_4\,ds$ on unit intervals. For $Z_3=\int |z_v||v|^3 f$, the existing absolute cubic gain and loss estimates give $|dZ_3/ds|\le16 M_4$. Starting at a point of bounded $M_4$ in the preceding unit interval gives $Z_3\le C$ everywhere.

A first moment follows without using a cone lower bound. For $z_v\ne0$,
$$|v|\le |z_v|\,|v|^3+|z_v|^{-1/2}.$$
The integral of the second term is controlled by (12). Take $t_0=1/(2R_*)$. Above $t_0$ the cost is at most $R_*/\sqrt{t_0}$. On $2^{-j-1}t_0<|z_v|\le2^{-j}t_0$, $j\ge0$, it is at most $48\sqrt 2 R_*^2\sqrt{t_0}\,2^{-j/2}$. The plane $z_v=0$ is volume null. Thus $M_1\le B_1$ uniformly, independently of any pointwise $M_4$ bound.

The triangle inequality now gives $\nu_f(v)\ge\rho|v|-B_1\ge\rho|v|/2$ on $|v|\ge L_*=1+16 B_1/5$. Use `Recovery.lean` only for $k=3$, and intersect every sign band in `Profile.cone_mass` with this fixed high-speed set. In detail, put $S=\sup_x M_4(x)$, finite for the individual profile. If $E$ is any measurable subset of $|v|\ge L_*$, $|z_v|\le u|v|$, maximize the absolute flux of $\mathbf1_E|v|^3$ on the compactified trajectory. At that slice loss equals gain, and
$$
\rho\left|\int_E z_v |v|^3 f\right|
 \le 2u\,\mathrm{loss}_E
 = 2u\,\mathrm{gain}_E
 \le24u^2\rho S .
$$
The bounds on $\rho,M_1,M_4$ used here extend to the two ends by continuity, with $S$ still profile-dependent. Since $\rho>0$, the flux is at most $24u^2 S$ everywhere. On each sign separately, the band $u|v|/2<|z_v|\le u|v|$ at high speed therefore has fourth moment at most $48uS$. Sum both signs and $u=t, t/2,\ldots$ to get at most $192tS$ in the high-speed cone. Outside the cone the fourth moment is at most $Z_3/t$. The low-speed part costs at most $L_*^4R_*$. Taking $t=1/512$ gives
$$
S\le (3/8) S+512\sup Z_3+L_*^4R_*.
$$
This yields the desired uniform fourth moment. No untruncated version of `Fluxes.cubic_loss`, `Fluxes.loss_floor` or `Fluxes.cone_floor` is needed.

## Dependency check

The order is (1)–(5) for centered fourth-moment averages, (6)–(10) for density on good slices, (11) for absolute normal flux, (12) and one-sided gain for the maximum density, then absolute cubic flux, first moment, high-speed loss, and fourth moment. The only extremal constants depending on an individual profile are finite by the prescribed end limits and continuity. They are absorbed or bounded before making any uniform conclusion. The argument does not assume a positive lower bound on temperature, a tangential mean bound, or a uniform velocity tail beyond what it proves. It uses the full interval balance, including grazing velocities, and needs no extra regularity or symmetry condition on competitors.

## Equivalent estimates useful for formalization

One can also do the centering by averaging over a second incoming velocity $w$. This avoids differentiating or selecting a center along the profile. Write $A_j(w)=\int |v-w|^j f(v)\,dv$ in this paragraph and $\mathcal R_4=\int A_4(w) f(w)\,dw$. For any fixed $w$, all three momentum fluxes give
$$\int z_v|v-w|^2 f(v)\,dv = H-2Pz_w+U|w|^2.$$
Completing the square shows this is at least $H-P^2/U=3U-1/U\ge2$. Also $2Pz_w\le |w|^2/2+2P^2$. Cauchy–Schwarz therefore gives $|w|^4\le 8P A_4(w)+32P^4$. Integration yields $M_4\le 8P\mathcal R_4+32P^4\rho$. Thus $P M_2$ in the integrated (1) is bounded by $\varepsilon\mathcal R_4+C_\varepsilon\rho$.

For (4), subtract $3|w||v|^2-|w|^3$ from $\Phi(v)$ inside the flux. Its signed flux is $3|w|H-|w|^3 U$. For $a=|v|$, $b=|w|$ and $r=|v-w|$, $2a^3-3ba^2+b^3=(a-b)^2(2a+b)$. The remaining absolute flux integrand divided by $f$ is bounded by $|z_v|r^2(2a+b)+Kz_v^2a^2\le C_K(r^4+b^2 z_v^2)$ by Young's inequality and $a^2z_v^2\le16r^4+4b^2z_v^2$ (split at $a=2b$). Integrate first in $v$, then average over $w$. This gives $|J|\le C(1+\mathcal R_4/\rho)$. Equations (3)–(5) follow with $\mathcal R_4/\rho$ replacing $A_4$ and a possibly different constant.

At a good slice, the pair estimates (8) and the bound for $\mathcal R_4/\rho$ give a bounded average of $A_2(w)+A_4(w)$ under $f(w)\,dw/\rho$. Choose one $w$ with both bounded. Then $|w|$ is bounded by the preceding inequality. The annulus argument still works around this $w$. For radii below $\eta$ the absolute energy contribution is at most $\eta\sqrt{P A_2(w)}$ by Cauchy–Schwarz. For radii above $R_0$ it is at most $(1/R_0+|w|/R_0^2) A_4(w)$. The middle contribution is bounded per unit mass by $(R_0+|w|)R_0^2$. This gives the same positive mass conclusion needed for (10).

## A shorter entropy argument for the same density estimate

The following variant combines (8)–(10) and avoids selecting any center or changing the spatial coordinate. The constants here use only the coarser height estimate proved in the original project.

Let $E$ be the event $r\le12|z_v|$ and $r\le12|z_w|$. The outgoing probability of its complement is at most $2\cdot 3/12=1/2$, by applying the height estimate to the two children and using conservation of $r$. Thus (6) tested with $\mathbf1_E$ gives $I_1/2\le 12e^9\rho Z+\mathcal D$. In physical coordinates
$$ |Z'|\le 48 e^9\rho Z+4\mathcal D. \tag{13}$$
For the second test use $\mathbf1_E\min(r^3,1)$, and put $N=\iint r\min(r^3,1) f(v)f(w)$. On the incoming event, $r\min(r^3,1)\le r^4\le12^4 z_v^2 z_w^2$, giving
$$ N/2\le12^4e^{8T+1}P^2+\mathcal D/T . \tag{14}$$

For any $L\ge1$ there is the elementary inequality
$$
z_w r^2\le z_w^2/P + P L^3 r\min(r^3,1)
                +(2r^4+z_v^2 z_w^2)/L .
$$
For $r\le L$, apply Young's inequality and $r^4\le L^3 r\min(r^3,1)$. For $r>L$ and $|z_w|\le2r$, use $2r^3\le 2r^4/L$. Otherwise $|z_v|\ge |z_w|-r>r$, so $|z_w|r^3\le z_v^2z_w^2$. Integrate and use `Fluxes.obstruction`, which gives $\int z_w r^2 f(w)\,dw\ge2$ at every $v$. This yields
$$
\rho\le P L^3 N+(2\mathcal R_4+P^2)/L . \tag{15}
$$

In the averaged-center formulation, (3) reads $J'+\mathcal R_4/8192\le C\rho$. Combine this with (14) and (15) and take $L\ge32768 C+1$ to obtain
$$
\rho/2+(16384/L)J'\le C_{L,T}+(2P L^3/T)\mathcal D .
$$
Since $|J|$ is bounded, first increasing $L$ and then $T$ gives, for every $\varepsilon>0$ and every $a<b'$,
$$\int_a^{b'}\rho\,dx\le\varepsilon+C_\varepsilon(b'-a). \tag{16}$$
Indeed the endpoint cost after integration is at most $65536\sup|J|/L$, and the entropy cost at most $4P L^3\int\mathcal D\,dx/T$. The constant $C_\varepsilon$ need only be finite. This estimate can also be obtained with `Profile.spend` applied directly to the continuous signed lower test containing $J'$, without treating $\mathcal D$ as everywhere finite.

Choose a fixed small interval length so that (16) makes $48e^9\int\rho\le1/2$ on every such interval. Each has some point of bounded density by averaging. Integrating (13) and absorbing half the profile's finite supremum gives the uniform $Z$ bound. With $B$ and $a=1/4096$ from the peak argument, use a physical interval of length $a/(48BR)$ in the indicated direction. The one-sided gain rate is at most $24BR$ there. Its density is at least $aR/(16B)$ and its integrated density at least $a^2/(768B^2)$. Inequality (16) with half that last constant bounds $R$. The absolute fourth-moment averages now follow from $M_4\le8P\mathcal R_4+32P^4\rho$ and (3) on physical intervals of length one. The same bound on $\rho$ converts `crude_change` into the required uniform $Z_3$ estimate. This version needs neither an extra entropy hypothesis nor any estimate for a derivative of the transverse mean.

## Restricted flux version used for the peak

A second use of the same entropy test simplifies the interval argument. Let $B\ge1$ bound $P$, the end entropy budget and the two constants in the tapered estimate. Write $Z_s=\int_s |z| f$ and let $S$ bound $Z=Z_V$ along one profile. For any measurable **fixed** $s$, the absolute change test for $\operatorname{sign}(z)\mathbf1_s$ is bounded by total gain plus total loss, hence by $2 I_1$. Use (6) on the unweighted event $E$ with arbitrary $T>0$. Integrating just the upper change bound gives
$$
 Z_s(x)\le Z_s(a)+4B/T+48e^{8T+1} S\int_a^x\rho,\qquad a\le x . \tag{17}
$$
This bound is independent of the size and geometry of $s$. In (16) use $\varepsilon/2$ and a length $\delta=\varepsilon/(2C_{\varepsilon/2})$ with $C_{\varepsilon/2}>0$. A minimizer $a$ of $\rho$ on $[x-\delta,x]$ satisfies both $\rho(a)\le D_\varepsilon=\varepsilon/\delta$ and $\int_a^x\rho\le\varepsilon$ by nonnegativity. The choices of $\delta,D_\varepsilon$ precede the choice of profile.

First use $s=V$, $T=1$, $\varepsilon=1/(96e^9)$ and $S=\sup Z$ over the compactified profile. Since $|z|\le1+z^2$ and $Z$ is continuous up to both ends, $S\le D_\varepsilon+5B+S/2$. Denote the resulting uniform bound by $A=2(D_\varepsilon+5B)>0$.

Next take $R$ to be the maximum density over the compactified profile. Take a finite $x$ with $\rho(x)\ge R/2$ and freeze $s=\{|z|\le 8A/R\}$. The slab bound for $|z|\le1/(512R)$ gives mass at most $R/8$. Outside $s$ the mass is at most $R Z(x)/(8A)\le R/8$. The remaining mass is at least $R/4$, so $Z_s(x)\ge1/2048$. In (17) choose $S=A$, $T=32768B$ and $\varepsilon=1/(8192\cdot48 e^{8T+1}A)$. The two error terms sum to at most $1/4096$. Consequently
$$
 1/4096\le Z_s(a)\le (8A/R)D_\varepsilon,\qquad R\le32768 A D_\varepsilon.
$$
This version only uses forward increments with $a\le x$. It uses no derivative of a moving cutoff. The angular estimate is valid for every $T>0$, so the smallness of the error here requires no smallness assumption on the shock.

## Lean proof map

The velocity estimates are in [TaperPair](Shock/TaperPair.lean), [TaperChange](Shock/TaperChange.lean), [Centered](Shock/Centered.lean), [TaperFlux](Shock/TaperFlux.lean) and [TaperPeak](Shock/TaperPeak.lean). [Probe](Shock/Probe.lean), [RelativeEvents](Shock/RelativeEvents.lean) and [PairEnergy](Shock/PairEnergy.lean) supply the entropy estimates for (13)–(15). The spatial argument uses [ShortIntervals](Shock/ShortIntervals.lean), [NormalFlux](Shock/NormalFlux.lean), [FluxWindow](Shock/FluxWindow.lean) and [Peak](Shock/Peak.lean). [First](Shock/First.lean) and [HighRecovery](Shock/HighRecovery.lean) avoid both invalid slice floors. [ProfileMoments](Shock/ProfileMoments.lean) combines the results. [PlainProfile](Shock/PlainProfile.lean) proves that the same bounds hold for every plain-function profile via `HardSphereShock.profile_estimates`. The Lean argument integrates the fixed-test balance directly with `Fluxes.taper_coercive`. The separate differential form `Profile.taper_derivative` is also proved. The [dependency paths](audit/estimate-paths.txt) show how `uniform_moments` uses the absolute normal flux estimate, normal slabs and high-speed triangle inequality, and how it enters weak uniqueness via the sonic limit.
